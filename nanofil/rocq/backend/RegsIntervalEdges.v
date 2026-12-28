(** The allocator marks each [[phi]] source on the
    edge that reads it. If that edge includes a
    [[poll]], the successor also needs its live
    inputs and phi destinations in registers that
    the runtime must preserve. *)

From Stdlib Require Import List Bool ZArith Lia Sorting.Sorted.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Plan Regs RegsProof LivenessRounds LivenessSweep LivenessCells RegsLiveSets RegsLiveTotal RegsGenKill RegsLiveFixed RegsLivePaths
  RegsColorChoice RegsColorSafe RegsCandidates RegsIntervalPoints RegsIntervalScan RegsColorCheck RegsIntervalBody.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition preserves_flags (polls more : poll_map) :=
  forall t, at_poll polls t -> at_poll more t.

Lemma flag_list ts polls :
  preserves_flags polls (mark_true_list ts polls) /\
  forall t, In t ts -> at_poll (mark_true_list ts polls) t.
Proof.
  revert polls. induction ts as [|i ts IH]; intro polls.
  - split; [intros t H; exact H|intros t H; contradiction].
  - cbn [mark_true_list].
    destruct (IH (zmap_add_nat i true polls)) as [Keep Later].
    assert (Flag : at_poll (zmap_add_nat i true polls) i).
    { unfold at_poll, zmap_find_nat, zmap_add_nat. now rewrite ZF.add_eq_o. }
    split.
    + intros t Old. apply Keep. destruct (Nat.eq_dec t i) as [->|Other]; [exact Flag|].
      unfold at_poll, zmap_find_nat, zmap_add_nat. now rewrite ZF.add_neq_o by lia.
    + intros t [<-|Member]; [now apply Keep|now apply Later].
Qed.

Definition header keep lin b :=
  nset_union (nset_at (rb_idx b) lin) (rblock_phi_defs_acc keep (rb_phis b) []).

Definition target_header keep blocks lin j :=
  let phis := match zmap_find_nat j blocks with
              | Some b => rblock_phi_defs_acc keep (rb_phis b) []
              | None => []
              end in
  nset_union (nset_at j lin) phis.

Lemma header_at keep bs lin b :
  rblocks_indexed 0 bs -> In b bs ->
  target_header keep (blocks_of bs) lin (rb_idx b) = header keep lin b.
Proof.
  intros Indexed Member. unfold target_header, blocks_of.
  now rewrite (build_rb_map_in _ _ _ _ Indexed Member).
Qed.

Lemma header_spec keep lin b :
  zmap_pts_wf lin ->
  pts_wf 0 (header keep lin b) /\
  forall t, In t (header keep lin b) <->
    In t (nset_at (rb_idx b) lin) \/ (kept keep t /\ In t (phi_defs_raw (rb_phis b))).
Proof.
  intro Good.
  destruct (nset_union_spec _ _ (Good (rb_idx b))
    (proj1 (rblock_phi_defs_spec keep (rb_phis b) []))) as [Sorted Members].
  split; [exact Sorted|]. intro t. unfold header. rewrite Members. now rewrite selected_phi_defs.
Qed.

Definition flagged keep blocks lin edges polls :=
  forall j t, In (j,true) edges -> In t (target_header keep blocks lin j) -> at_poll polls t.

(** ## Marking the outgoing edges

    The edge uses of every successor get the same
    point just after the jump. The live values that
    cross the edge get a later point. *)

Theorem outgoing_marks keep blocks lin i edges p m polls :
  ordered m ->
  let '(after,more) := mark_poll_succs keep blocks lin i edges p m polls in
  ordered after /\ extends m after /\ preserves_flags polls more /\
  flagged keep blocks lin edges more /\
  forall t, on_edge keep blocks i edges t -> covers after t p.
Proof.
  revert m polls. induction edges as [|[j poll] edges IH]; intros m polls Good.
  - split; [exact Good|]. split; [apply extends_refl|].
    split; [intros t H; exact H|]. split.
    + intros k t H. contradiction.
    + intros t (k & flag & [] & _).
  - cbn [mark_poll_succs]. fold (edge_arguments keep blocks i j)
      (target_header keep blocks lin j).
    set (extra := edge_arguments keep blocks i j).
    set (updated := if poll then mark_true_list (target_header keep blocks lin j) polls else polls).
    destruct (list_marks p extra m Good) as [Ready [Grow Uses]].
    specialize (IH _ updated Ready).
    destruct (mark_poll_succs _ _ _ _ _ _ _ _) as [after more].
    destruct IH as (Ordered & Later & Next & Flags & Sources).
    destruct (flag_list (target_header keep blocks lin j) polls) as [Prior Saved].
    split; [exact Ordered|]. split; [exact (extends_trans _ _ _ Grow Later)|].
    split.
    + intros t Old. apply Next. unfold updated. destruct poll; [now apply Prior|exact Old].
    + split.
      * intros k t [Eq|Rest] Member.
        -- injection Eq as <- ->. now apply Next, Saved.
        -- exact (Flags k t Rest Member).
      * intros t (k & mode & [Eq|Rest] & Member).
        -- injection Eq as <- <-. now apply Later, Uses.
        -- apply Sources. now exists k,mode.
Qed.
