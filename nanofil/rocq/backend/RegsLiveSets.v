(** The register allocator reads two sets at a block
    exit. A temporary may be live at the start of a
    successor or used by a [[phi]] node on the edge.
    The second set omits the edge uses. We identify
    both sets exactly so we can relate different
    runs of register allocation. *)

From Stdlib Require Import List Bool ZArith Lia Sorting.Sorted.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Plan Regs RegsProof LivenessRounds LivenessSweep LivenessCells.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Lemma points_sorted xs :
  pts_wf 0 xs -> StronglySorted Nat.lt xs.
Proof.
  induction xs as [|x xs IH]; [constructor|].
  intros [_ Tail]. constructor.
  - apply IH. exact (pts_wf_weaken _ _ _ (Nat.le_0_l _) Tail).
  - apply Forall_forall. intros t Member. exact (in_pts_ge_bound _ _ _ Tail Member).
Qed.

Lemma gen_kill_sorted keep rb :
  let pair := rblock_gen_kill keep rb in
  pts_wf 0 (fst pair) /\ pts_wf 0 (snd pair).
Proof.
  unfold rblock_gen_kill.
  destruct (gk_defs_step _ _ _) as [defs0 kill0].
  destruct (gk_insts_step _ _ _ _ _) as [[defs1 gen1] kill1].
  split; apply nset_of_list_spec.
Qed.

Definition edge_arguments keep blocks i j :=
  match zmap_find_nat j blocks with
  | Some b => rblock_phi_edge_uses_acc keep i (rb_phis b) []
  | None => []
  end.

Lemma edge_arguments_sorted keep blocks i j :
  pts_wf 0 (edge_arguments keep blocks i j).
Proof.
  unfold edge_arguments. destruct (zmap_find_nat j blocks) as [b|]; [|exact I].
  apply rblock_phi_edge_uses_spec.
Qed.

Definition along (edges : list (nat * bool)) (test : nat -> Prop) :=
  exists j poll, In (j,poll) edges /\ test j.

Lemma along_cons i p edges test :
  along ((i,p) :: edges) test <-> test i \/ along edges test.
Proof.
  split.
  - intros (j & flag & [Eq|Later] & Good).
    + injection Eq as <- <-. now left.
    + right. now exists j,flag.
  - intros [Good|(j & flag & Later & Good)].
    + exists i,p. split; [now left|exact Good].
    + exists j,flag. split; [now right|exact Good].
Qed.

Definition crosses lin edges t := along edges (fun j => In t (nset_at j lin)).
Definition on_edge keep blocks i edges t :=
  along edges (fun j => In t (edge_arguments keep blocks i j)).

Theorem exit_sets_spec keep blocks lin i edges out across :
  zmap_pts_wf lin -> pts_wf 0 out -> pts_wf 0 across ->
  let r := succs_live_out keep blocks lin i edges out across in
  pts_wf 0 (fst r) /\ pts_wf 0 (snd r) /\
  (forall t, In t (fst r) <-> In t out \/ crosses lin edges t \/ on_edge keep blocks i edges t) /\
  (forall t, In t (snd r) <-> In t across \/ crosses lin edges t).
Proof.
  intro Sorted. revert out across.
  induction edges as [|[j poll] edges IH]; intros out across Out Across.
  - split; [exact Out|]. split; [exact Across|]. split; intro t.
    + cbn [succs_live_out fst]. split; [now left|].
      intros [Here|[(k & p & [] & _)|(k & p & [] & _)]]; exact Here.
    + cbn [succs_live_out snd]. split; [now left|].
      intros [Here|(k & p & [] & _)]; exact Here.
  - cbn [succs_live_out]. fold (edge_arguments keep blocks i j).
    destruct (nset_union_spec _ _ Out (Sorted j)) as [S1 U1].
    destruct (nset_union_spec _ _ S1 (edge_arguments_sorted keep blocks i j)) as [S2 U2].
    destruct (nset_union_spec _ _ Across (Sorted j)) as [S3 U3].
    destruct (IH _ _ S2 S3) as [End [Cross [First Second]]].
    split; [exact End|]. split; [exact Cross|]. split; intro t.
    + rewrite First, U2, U1. unfold crosses, on_edge. rewrite !along_cons. tauto.
    + rewrite Second, U3. unfold crosses. rewrite along_cons. tauto.
Qed.


(** ## The block equation

    A block requires a temporary on entry when it
    reads that temporary before its first definition.
    It also requires a value needed at the exit if
    the block supplies no definition of its own. *)

Definition at_end keep blocks lin rb :=
  succs_live_out keep blocks lin (rb_idx rb) (rb_succs rb) [] [].

Definition equation keep blocks rb lin :=
  let pair := rblock_gen_kill keep rb in
  nset_union (fst pair) (nset_sub (fst (at_end keep blocks lin rb)) (snd pair)).

Definition needs_exit keep blocks lin rb t :=
  crosses lin (rb_succs rb) t \/ on_edge keep blocks (rb_idx rb) (rb_succs rb) t.

Definition needs_entry keep blocks lin rb t :=
  In t (fst (rblock_gen_kill keep rb)) \/
  (needs_exit keep blocks lin rb t /\ ~ In t (snd (rblock_gen_kill keep rb))).

Lemma at_end_spec keep blocks lin rb :
  zmap_pts_wf lin ->
  let r := at_end keep blocks lin rb in
  pts_wf 0 (fst r) /\ pts_wf 0 (snd r) /\
  (forall t, In t (fst r) <-> needs_exit keep blocks lin rb t) /\
  (forall t, In t (snd r) <-> crosses lin (rb_succs rb) t).
Proof.
  intro Sorted. unfold at_end.
  destruct (exit_sets_spec keep blocks lin (rb_idx rb) (rb_succs rb) [] [] Sorted I I)
    as [Out [Across [Exits Crosses]]].
  split; [exact Out|]. split; [exact Across|]. split; intro t.
  - rewrite Exits. unfold needs_exit. cbn [In]. tauto.
  - rewrite Crosses. cbn [In]. tauto.
Qed.

Lemma equation_spec keep blocks rb lin :
  zmap_pts_wf lin -> pts_wf 0 (equation keep blocks rb lin) /\
  forall t, In t (equation keep blocks rb lin) <-> needs_entry keep blocks lin rb t.
Proof.
  intro Sorted.
  destruct (gen_kill_sorted keep rb) as [Gen Kill].
  destruct (at_end_spec keep blocks lin rb Sorted) as [Out [_ [Exits _]]].
  destruct (nset_sub_spec _ _ Out Kill) as [Ok Diff].
  destruct (nset_union_spec _ _ Gen Ok) as [Ready Both].
  split; [exact Ready|]. intro t. unfold equation. rewrite Both, Diff, Exits. reflexivity.
Qed.

Lemma indexed_unique bs i a b :
  rblocks_indexed i bs -> In a bs -> In b bs -> rb_idx a = rb_idx b -> a = b.
Proof.
  intros Indexed First Second Same.
  pose proof (build_rb_map_in _ _ (ZMap.empty rblock) _ Indexed First) as E.
  rewrite Same, (build_rb_map_in _ _ _ _ Indexed Second) in E. congruence.
Qed.

Lemma equation_grows keep blocks a s u t :
  zmap_pts_wf s -> zmap_pts_wf u ->
  (forall i, In t (nset_at i s) -> In t (nset_at i u)) ->
  In t (equation keep blocks a s) -> In t (equation keep blocks a u).
Proof.
  intros S U Le. rewrite (proj2 (equation_spec _ _ _ _ S)),
    (proj2 (equation_spec _ _ _ _ U)).
  unfold needs_entry, needs_exit, crosses, along.
  intros [Gen|[[[j [p [Edge Has]]]|On] Kill]].
  - now left.
  - right. split; [left|exact Kill]. exists j,p. split; [exact Edge|now apply Le].
  - right. split; [now right|exact Kill].
Qed.
