(** The allocator computes liveness for a set of
    candidates. The validator repeats the computation
    for the temporaries that actually received a
    register. Both computations agree on each retained
    temporary because the paths to its uses are the
    same in both runs. *)

From Stdlib Require Import List Bool ZArith Lia Sorting.Sorted.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Plan Regs RegsProof LivenessRounds LivenessSweep LivenessCells RegsLiveSets RegsLiveTotal RegsGenKill RegsLiveFixed.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Finite paths to a use

    To need a temporary on entry, a block must use
    it before defining it or pass it to a successor.
    A use in a phi node belongs to the incoming edge.
    A cycle with no use cannot generate liveness. *)

Inductive required (bs : list rblock) (t : nat) : nat -> Prop :=
| InBlock b : In b bs -> generated b t -> required bs t (rb_idx b)
| OnEdge b next p :
    In b bs -> In next bs -> In (rb_idx next,p) (rb_succs b) ->
    ~ killed b t -> In t (phi_edge_uses_raw (rb_idx b) (rb_phis next)) ->
    required bs t (rb_idx b)
| Through b j p :
    In b bs -> In (j,p) (rb_succs b) -> ~ killed b t ->
    required bs t j -> required bs t (rb_idx b).

Definition justified keep bs lin :=
  zmap_pts_wf lin /\
  forall i t, In t (nset_at i lin) -> kept keep t /\ required bs t i.

Lemma justified_empty keep bs : justified keep bs empty.
Proof.
  split; [exact empty_sorted|]. intros i t Here. rewrite read_empty in Here. contradiction.
Qed.

Lemma equation_justified keep bs lin b t :
  rblocks_wf bs -> justified keep bs lin -> In b bs ->
  In t (equation keep (blocks_of bs) b lin) ->
  kept keep t /\ required bs t (rb_idx b).
Proof.
  intros Graph [Sorted Paths] Member.
  rewrite (proj2 (equation_spec _ _ _ _ Sorted)). unfold needs_entry.
  destruct (block_demands keep b t) as [Gen Kill]. rewrite Gen, Kill.
  intros [[Keep Use]|[End Before]].
  - split; [exact Keep|]. now apply InBlock.
  - destruct End as [(j & p & Edge & Used)|(j & p & Edge & Phi)].
    + destruct (Paths j t Used) as [Keep Path]. split; [exact Keep|].
      apply (Through _ _ _ _ _ Member Edge); [tauto|exact Path].
    + destruct (target_block _ _ _ _ Graph Member Edge) as (next & There & <-).
      apply (proj1 (edge_arguments_spec _ _ _ _ _ (proj1 Graph) There)) in Phi
        as [Keep Use]. split; [exact Keep|].
      apply (OnEdge _ _ _ _ _ Member There Edge); [tauto|exact Use].
Qed.

Lemma visit_justified keep bs lin b :
  rblocks_wf bs -> justified keep bs lin -> In b bs ->
  justified keep bs (fst (visit keep (blocks_of bs) b lin)).
Proof.
  intros Graph Paths Member.
  unfold visit, replace. destruct (nset_eqb _ _) eqn:Test; [exact Paths|].
  cbn [fst]. set (new := equation keep (blocks_of bs) b lin). split.
  - intro i. change (pts_wf 0 (lookup (write lin (rb_idx b) new) i)).
    destruct (Nat.eq_dec i (rb_idx b)) as [->|Other].
    + rewrite read_written. exact (proj1 (equation_spec _ _ _ _ (proj1 Paths))).
    + rewrite read_unchanged by exact Other. exact (proj1 Paths i).
  - intros i t. fold (lookup (write lin (rb_idx b) new) i).
    destruct (Nat.eq_dec i (rb_idx b)) as [->|Other].
    + rewrite read_written. exact (equation_justified _ _ _ _ _ Graph Paths Member).
    + rewrite read_unchanged by exact Other. exact (proj2 Paths i t).
Qed.

Lemma round_justified keep bs lin :
  rblocks_wf bs -> justified keep bs lin ->
  justified keep bs (fst (round keep (blocks_of bs) bs lin)).
Proof.
  intros Graph Paths. unfold round, pass.
  assert (Preserve : forall xs s flag, incl xs bs -> justified keep bs s ->
    justified keep bs (fst (sweep (visit keep (blocks_of bs)) xs s flag))).
  { induction xs as [|b xs IH]; intros s flag Sub Here; [exact Here|].
    rewrite sweep_cons. apply IH.
    - intros x H. apply Sub. now right.
    - apply (visit_justified _ _ _ _ Graph Here). apply Sub. now left. }
  apply Preserve; [|exact Paths]. intros b Member. now rewrite reverse_member in Member.
Qed.

Lemma liveness_justified keep bs lin out across :
  rblocks_wf bs -> rblock_liveness keep bs = Some (lin,out,across) ->
  justified keep bs lin.
Proof.
  intro Graph. unfold rblock_liveness. generalize 40. intros fuel Built.
  fold (blocks_of bs) (generators keep bs) empty in Built.
  rewrite (rounds_eq _ _ _ _ _ (proj1 Graph)) in Built.
  pose proof (iterate_preserves (round keep (blocks_of bs) bs) (justified keep bs) fuel
    (fun s => round_justified _ _ s Graph) empty (justified_empty _ _)) as Paths.
  destruct (iterate _ _ _) as [start [|]]; [discriminate|].
  destruct (build_out_across_maps _ _ _ _ _ _) as [last leaving].
  injection Built as <- <- <-. exact Paths.
Qed.


(** ## Retaining a candidate

    We prove the converse by induction on a path.
    Once we know which paths require a value, a
    second pass can drop other candidates without
    changing the answer for that value. *)

Section Solution.
Context {keep : option (ZMap.t unit)} {bs : list rblock} {lin out across : table}.
Hypothesis Graph : rblocks_wf bs.
Hypothesis Live : rblock_liveness keep bs = Some (lin,out,across).

Lemma solved_entry b t :
  In b bs ->
  (In t (nset_at (rb_idx b) lin) <->
   (kept keep t /\ generated b t) \/
   (needs_exit keep (blocks_of bs) lin b t /\ ~ (kept keep t /\ killed b t))).
Proof.
  intro Member. pose proof (liveness_solved _ _ _ _ _ (proj1 Graph) Live) as Solved.
  rewrite (incoming _ _ _ _ _ Solved b Member),
    (proj2 (equation_spec _ _ _ _ (sorted_in _ _ _ _ _ Solved))).
  unfold needs_entry. now rewrite (proj1 (block_demands keep b t)), (proj2 (block_demands keep b t)).
Qed.

Lemma required_live i t :
  kept keep t -> required bs t i -> In t (nset_at i lin).
Proof.
  intros Keep Path. induction Path as
    [b Member Gen|b next p Member There Edge NotKilled Use|
     b j p Member Edge NotKilled Path IH].
  - rewrite (solved_entry _ _ Member). now left.
  - rewrite (solved_entry _ _ Member). right. split; [|tauto].
    right. exists (rb_idx next),p. split; [exact Edge|].
    rewrite (edge_arguments_spec _ _ _ _ _ (proj1 Graph) There). now split.
  - rewrite (solved_entry _ _ Member). right. split; [|tauto].
    left. now exists j,p.
Qed.

Theorem live_iff i t :
  In t (nset_at i lin) <-> kept keep t /\ required bs t i.
Proof.
  split.
  - exact (proj2 (liveness_justified _ _ _ _ _ Graph Live) i t).
  - intros [Keep Path]. now apply required_live.
Qed.

Definition incoming_use bs b t :=
  along (rb_succs b) (required bs t).

Definition uses_edge bs b t :=
  exists next p, In next bs /\ In (rb_idx next,p) (rb_succs b) /\
    In t (phi_edge_uses_raw (rb_idx b) (rb_phis next)).

Lemma across_iff b t :
  In b bs ->
  (In t (nset_at (rb_idx b) across) <-> kept keep t /\ incoming_use bs b t).
Proof.
  intro Member. pose proof (liveness_solved _ _ _ _ _ (proj1 Graph) Live) as Solved.
  rewrite (crossing _ _ _ _ _ Solved b Member),
    (proj2 (proj2 (proj2 (at_end_spec _ _ _ _ (sorted_in _ _ _ _ _ Solved))))).
  split.
  - intros (j & p & Edge & Used).
    apply live_iff in Used as [Keep Path]. split; [exact Keep|]. now exists j,p.
  - intros [Keep (j & p & Edge & Path)]. exists j,p. split; [exact Edge|]. now apply live_iff.
Qed.

Theorem out_iff b t :
  In b bs ->
  (In t (nset_at (rb_idx b) out) <-> kept keep t /\ (incoming_use bs b t \/ uses_edge bs b t)).
Proof.
  intro Member. pose proof (liveness_solved _ _ _ _ _ (proj1 Graph) Live) as Solved.
  rewrite (outgoing _ _ _ _ _ Solved b Member),
    (proj1 (proj2 (proj2 (at_end_spec _ _ _ _ (sorted_in _ _ _ _ _ Solved))))).
  split.
  - intros [(j & p & Edge & Used)|(j & p & Edge & Phi)].
    + apply live_iff in Used as [Keep Path]. split; [exact Keep|]. left. now exists j,p.
    + destruct (target_block _ _ _ _ Graph Member Edge) as (next & There & <-).
      rewrite (edge_arguments_spec _ _ _ _ _ (proj1 Graph) There) in Phi.
      destruct Phi as [Keep Use]. split; [exact Keep|]. right. now exists next,p.
  - intros [Keep [(j & p & Edge & Path)|(next & p & There & Edge & Use)]].
    + left. exists j,p. split; [exact Edge|]. now apply live_iff.
    + right. exists (rb_idx next),p. split; [exact Edge|].
      rewrite (edge_arguments_spec _ _ _ _ _ (proj1 Graph) There). now split.
Qed.

End Solution.


Theorem live_agreement bs first lin out across second lin' out' across' t :
  rblocks_wf bs ->
  rblock_liveness first bs = Some (lin,out,across) ->
  rblock_liveness second bs = Some (lin',out',across') ->
  kept first t -> kept second t ->
  (forall i, In t (nset_at i lin) <-> In t (nset_at i lin')) /\
  (forall b, In b bs ->
    (In t (nset_at (rb_idx b) out) <-> In t (nset_at (rb_idx b) out')) /\
    (In t (nset_at (rb_idx b) across) <-> In t (nset_at (rb_idx b) across'))).
Proof.
  intros Graph Run Again First Second. split.
  - intro i. rewrite (live_iff Graph Run), (live_iff Graph Again). tauto.
  - intros b Member. rewrite (out_iff Graph Run _ _ Member), (out_iff Graph Again _ _ Member),
      (across_iff Graph Run _ _ Member), (across_iff Graph Again _ _ Member). tauto.
Qed.

Lemma demanded_live keep bs lin out across b t :
  rblocks_wf bs -> rblock_liveness keep bs = Some (lin,out,across) -> In b bs ->
  (In t (nset_at (rb_idx b) lin) <->
    kept keep t /\ In t (demanded b (nset_at (rb_idx b) out))).
Proof.
  intros Graph Run Member.
  rewrite (solved_entry Graph Run _ _ Member), demanded_spec.
  pose proof (liveness_solved _ _ _ _ _ (proj1 Graph) Run) as Solved.
  assert (Exit : In t (nset_at (rb_idx b) out) <-> needs_exit keep (blocks_of bs) lin b t).
  { rewrite (outgoing _ _ _ _ _ Solved b Member).
    exact (proj1 (proj2 (proj2 (at_end_spec _ _ _ _ (sorted_in _ _ _ _ _ Solved)))) t). }
  pose proof (out_iff Graph Run b t Member) as End. tauto.
Qed.
