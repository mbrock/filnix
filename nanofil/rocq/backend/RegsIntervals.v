(** Each block contributes a range for each of its
    live temporaries. Later blocks may merge those
    ranges. We show that all points required by
    the validator still belong to the final ranges. *)

From Stdlib Require Import List Bool ZArith Lia Sorting.Sorted.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Plan Regs RegsProof LivenessRounds LivenessSweep LivenessCells RegsLiveSets RegsLiveTotal RegsGenKill RegsLiveFixed RegsLivePaths
  RegsColorChoice RegsColorSafe RegsCandidates RegsIntervalPoints RegsIntervalScan RegsColorCheck RegsIntervalBody RegsIntervalEdges RegsIntervalBlock.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition includes_marks ivm m := forall t p, covers m t p -> occupies ivm t p.

Definition records_block keep bs lin out ivm calls polls b :=
  exists p m, block_marks keep (blocks_of bs) lin out b p m calls polls /\
    includes_marks ivm m.

Record intervals_for keep bs lin out todo params first pt ivm calls polls : Prop := {
  ranges_ordered : intervals_ok ivm;
  calls_ordered : pts_wf 0 calls;
  records_all : forall b, In b todo -> records_block keep bs lin out ivm calls polls b;
  parameter_marks : first = true -> todo <> [] ->
    forall t, In t params -> occupies ivm t pt
}.

Lemma expand_marks keep blocks lin out b p m calls more flags polls :
  incl calls more -> preserves_flags flags polls ->
  block_marks keep blocks lin out b p m calls flags ->
  block_marks keep blocks lin out b p m more polls.
Proof.
  intros Calls Polls [Start Steps Last Edge].
  constructor; [exact Start| |exact Last|].
  - exact (extend_scan _ _ _ _ _ _ _ (extends_refl m) Calls Steps).
  - intros j t Here Need. now apply Polls, (Edge j).
Qed.

Lemma intervals_cons keep blocks lin across params first pt b rest ivm calls polls :
  build_intervals_blocks keep blocks lin across params first pt (b :: rest) ivm calls polls =
  let '(j, m, more, flags) := interval_block keep blocks lin across params first pt b calls polls in
  build_intervals_blocks keep blocks lin across [] false j rest
    (flush_block_lh (ZMap.elements m) ivm) more flags.
Proof.
  cbn [build_intervals_blocks]. unfold interval_block, initial_marks, header, empty_points.
  destruct (scan_rinsts_points _ _ _ _ _) as [[j body] more].
  destruct (mark_poll_succs _ _ _ _ _ _ _ _) as [m flags]. reflexivity.
Qed.


Theorem intervals_spec keep bs lin out across todo params first pt ivm calls flags :
  rblocks_wf bs -> rblock_liveness keep bs = Some (lin,out,across) ->
  incl todo bs -> pts_wf 0 params -> intervals_ok ivm ->
  let '(final,more,polls) :=
    build_intervals_blocks keep (blocks_of bs) lin across params first pt todo ivm calls flags in
  extend_ranges ivm final /\ incl calls more /\ preserves_flags flags polls /\
  intervals_for keep bs lin out todo params first pt final more polls.
Proof.
  intros Graph Live. revert params first pt ivm calls flags.
  induction todo as [|b rest IH]; intros params first pt ivm calls flags Part Params Ordered.
  - cbn [build_intervals_blocks]. split; [intros t i H; exact H|].
    split; [intros x H; now apply (proj2 (nset_of_list_spec calls))|].
    split; [intros t H; exact H|]. constructor.
    + exact Ordered.
    + exact (proj1 (nset_of_list_spec calls)).
    + intros b H. contradiction.
    + intros _ H. contradiction.
  - rewrite intervals_cons.
    pose proof (block_spec _ _ _ _ _ _ first pt b calls flags Graph Live
      (Part _ (or_introl eq_refl)) Params) as Block.
    destruct (interval_block _ _ _ _ _ _ _ _ _ _) as [[[j m] extra] marked_polls].
    destruct Block as (Points & Calls & Polls & Marks & Args).
    destruct (add_block _ _ Points Ordered) as (Ready & Grow & Include).
    specialize (IH [] false j _ extra marked_polls
      (fun x H => Part _ (or_intror H)) I Ready).
    destruct (build_intervals_blocks _ _ _ _ _ _ _ _ _ _ _) as [[final more] polls].
    destruct IH as (Later & Saved & Flags & Final).
    split; [intros t i H; now apply Later, Grow|].
    split; [intros i H; now apply Saved, Calls|].
    split; [intros t H; now apply Flags, Polls|].
    destruct Final as [Sorted Pts All _]. constructor; [exact Sorted|exact Pts| |].
    + intros a [<-|Member]; [|now apply All]. exists pt,m. split.
      * exact (expand_marks _ _ _ _ _ _ _ _ _ _ _ Saved Flags Marks).
      * intros t p H. now apply Later, Include.
    + intros First _ t Here. now apply Later, Include, Args.
Qed.

Definition retained_params keep params := nset_of_list (filter_keep_acc keep params []).

Definition computed_intervals keep bs lin across params :=
  build_intervals_blocks keep (blocks_of bs) lin across (retained_params keep params)
    true 0 bs (ZMap.empty (list ival)) [] (ZMap.empty bool).

Theorem computed_intervals_spec keep bs lin out across params ivm calls polls :
  rblocks_wf bs -> rblock_liveness keep bs = Some (lin,out,across) ->
  computed_intervals keep bs lin across params = (ivm,calls,polls) ->
  intervals_for keep bs lin out bs (retained_params keep params) true 0 ivm calls polls.
Proof.
  intros Graph Live Computed.
  assert (Empty : intervals_ok (ZMap.empty (list ival))).
  { intros t ivs. unfold zmap_find_nat. rewrite ZF.empty_o. discriminate. }
  pose proof (intervals_spec _ _ _ _ _ _ (retained_params keep params) true 0 _ []
    (ZMap.empty bool) Graph Live (incl_refl bs) (proj1 (nset_of_list_spec _)) Empty) as Step.
  fold (computed_intervals keep bs lin across params) in Step.
  rewrite Computed in Step. exact (proj2 (proj2 (proj2 Step))).
Qed.
