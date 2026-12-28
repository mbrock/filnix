(** Scheduling can widen a check and replace another
    with a renewal. We describe what reaches the emitter.
    It prepares both instructions as ordinary checks. A
    check that fitted before scheduling still fits in the
    immediate field of the size comparison. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate ValidFast.
From Backend Require Import CheckReuse CheckRenew Schedule Fuse.
From Backend Require ScheduleProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition scheduled_point i t :=
  exists w u fuel moved,
    ScheduleProof.widening i w /\
    ScheduleProof.single_renewal w u /\
    t = repointed_inst fuel moved u.

Lemma scheduled_instructions bad fuel moved restore xs ys zs :
  Forall2 ScheduleProof.widening xs ys ->
  Forall2 ScheduleProof.single_renewal ys zs ->
  Forall2 scheduled_point xs (ScheduleProof.compare_insts bad fuel moved restore ys zs).
Proof.
  intro W. revert zs.
  induction W as [|i w xs ys W Ws IH]; intros zs R; inversion R as [|w' u ys' us E Es];
    subst; [destruct restore; constructor|].
  specialize (IH _ Es). destruct restore.
  - change (Forall2 scheduled_point (i::xs)
      (ScheduleProof.restored_point bad fuel moved w u ::
       repointed_or_restored_insts bad fuel moved ys us)).
    constructor; [|exact IH]. destruct (ScheduleProof.restored_choice bad fuel moved w u) as [-> | ->].
    + exists w,w,O,nm_empty. split; [exact W|]. split; [now left|].
      symmetry. apply ScheduleProof.repoint_zero.
    + exists w,u,fuel,moved. now repeat split.
  - constructor; [|exact IH]. exists w,u,O,nm_empty.
    split; [exact W|]. split; [exact E|]. symmetry. apply ScheduleProof.repoint_zero.
Qed.

Lemma scheduled_blocks bad fuel moved restore bs cs ds :
  Forall2 (ScheduleProof.paired_block ScheduleProof.widening) bs cs ->
  Forall2 (ScheduleProof.paired_block ScheduleProof.single_renewal) cs ds ->
  Forall2 (ScheduleProof.paired_block scheduled_point) bs
    (ScheduleProof.compare_blocks bad fuel moved restore cs ds).
Proof.
  intro W. revert ds.
  induction W as [|b c bs cs W Ws IH]; intros ds R; inversion R as [|c' e cs' es E Es];
    subst; [destruct restore; constructor|].
  specialize (IH _ Es).
  destruct W as (L & P & J & Ins), E as (M & Q & K & Steps).
  pose proof (scheduled_instructions bad fuel moved restore _ _ _ Ins Steps) as Done.
  destruct restore; constructor; try exact IH.
  all: unfold ScheduleProof.paired_block; cbn [b_label b_phis b_jump b_insts];
       rewrite L, P, J, M, Q, K; now repeat split.
Qed.

Theorem scheduled_layout f :
  ScheduleProof.paired_func scheduled_point f (schedule_checks_func f).
Proof.
  unfold schedule_checks_func.
  pose proof (ScheduleProof.widened_layout f) as (N & L & R & P & W).
  set (g := widened_func f) in *.
  pose proof (ScheduleProof.renewal_layout RNAny g ltac:(discriminate)) as (N' & L' & R' & P' & E).
  set (h := renew_checks_func RNAny g) in *.
  unfold ScheduleProof.paired_func, repointed_func.
  destruct (moved_pairs_blocks _ _) as [|pair pairs].
  - rewrite N, L, R, P, N', L', R', P'. repeat split.
    exact (scheduled_blocks nm_empty O nm_empty false _ _ _ W E).
  - cbn [fn_name fn_linkage fn_ret fn_params fn_blocks].
    rewrite N, L, R, P, N', L', R', P'. repeat split.
    exact (scheduled_blocks _ _ _ true _ _ _ W E).
Qed.

(** ## What the emitter sees

    The emitter discards the proof name that supplies a
    renewal. Restoring an instruction or choosing a new
    source for it leaves the prepared check unchanged.
    Only widening can increase its size. *)

Lemma prepared_repoint fuel moved i :
  prepared_check (repointed_inst fuel moved i) = prepared_check i.
Proof.
  destruct i; try reflexivity. destruct k; try reflexivity. destruct o; try reflexivity.
  destruct args as [|[| |] [|p [|]]]; reflexivity.
Qed.

Lemma prepared_renewal i t :
  ScheduleProof.single_renewal i t -> prepared_check t = prepared_check i.
Proof.
  intros [<-|(q & o & p & lo & hi & r & al & src & -> & Test & ->)]; [reflexivity|].
  destruct o; try discriminate; injection Test as <- <- <- <-; reflexivity.
Qed.

Theorem scheduled_preparation i t :
  scheduled_point i t ->
  prepared_check t = prepared_check i \/
  exists q lo hi r al p h,
    i = Let q A (Check lo hi r al) [p] /\
    prepared_check t = Let q A (Check lo h r al) [p] /\
    hi < h /\ h - lo <= 2147483647.
Proof.
  intros (w & u & fuel & moved & Wide & Renew & ->).
  rewrite prepared_repoint, (prepared_renewal _ _ Renew).
  destruct Wide as [<-|(q & lo & hi & r & al & p & h & -> & -> & Larger & Size)].
  - now left.
  - right. exists q,lo,hi,r,al,p,h. now repeat split.
Qed.

Theorem scheduled_check q lo hi r al p t :
  hi - lo <= 2147483647 ->
  scheduled_point (Let q A (Check lo hi r al) [p]) t ->
  exists h, hi <= h /\ h - lo <= 2147483647 /\
    (t = Let q A (Check lo h r al) [p] \/
     t = Let q A (CheckAhead lo h r al hi) [p] \/
     exists src, t = Let q A (Renew lo h r al) [Tmp src;p]).
Proof.
  intros Fit (w & u & fuel & moved & Wide & Renew & ->).
  destruct Wide as [<-|(n & a & b & s & m & ptr & h & E & -> & Larger & Size)].
  - exists hi. split; [lia|]. split; [exact Fit|].
    destruct Renew as [<-|(n & o & v & a & b & s & m & src & E & Test & ->)].
    + now left.
    + injection E as <- <- <-. injection Test as <- <- <- <-. right. right. eexists. reflexivity.
  - injection E as <- <- <- <- <- <-. exists h. split; [lia|]. split; [exact Size|].
    destruct Renew as [<-|(n & o & v & a & b & s & m & src & Eq & Test & ->)].
    + right. now left.
    + injection Eq as <- <- <-. injection Test as <- <- <- <-. right. right. eexists. reflexivity.
Qed.

Corollary scheduled_emittable q hi r al p t :
  emitted_check (Check 0 hi r al) = true ->
  scheduled_point (Let q A (Check 0 hi r al) [p]) t ->
  exists h, hi <= h /\ prepared_check t = Let q A (Check 0 h r al) [p] /\
    emitted_check (Check 0 h r al) = true.
Proof.
  cbn [emitted_check]. rewrite !andb_true_iff, Z.ltb_lt, Z.leb_le.
  intros [[Positive Bound] Aligned] Edit.
  destruct (scheduled_check q 0 hi r al p t ltac:(lia) Edit) as (h & Larger & Fit & Shape).
  exists h. split; [exact Larger|]. split.
  - destruct Shape as [-> | [-> | [src ->]]]; reflexivity.
  - rewrite !andb_true_iff, Z.ltb_lt, Z.leb_le. split; [lia|exact Aligned].
Qed.
