(** We extend the allocation checker at a call to
    [free]. The executable analysis keeps its original
    row format. Each verified row has a history that
    identifies the current heap on the path taken. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Checks Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt
  Amd64NativeHeap Amd64Poll Amd64AuditWorld Amd64AuditState Amd64AuditTransfer
  Amd64AuditRegisters Amd64AuditClaims Amd64AuditCheck Amd64AuditAlloc
  Amd64AuditAllocFresh Amd64AuditAllocWorld
  Amd64AuditAllocOriginal Amd64Release Amd64ReleaseWorld Amd64ReleaseOriginal
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditRun Amd64AuditABI
  Amd64AuditAllocWords Amd64AuditAllocCall Amd64AuditAllocStep
  Amd64ReleaseModel Amd64ReleaseCall Amd64ReleaseHistory.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition release_transfer a code cx pc row op :=
  if release_call a code pc row op then
    Some (AllocationRow true (release_reset (allocation_facts row)))
  else allocation_transfer a (release_code code) cx pc row op.

(** ## Justifying the instruction

    On an ordinary instruction the checker uses the
    permissions of the current heap. A call to [free]
    requires a prior allocation. The checker validates
    both words even when a previous iteration may have
    already released the object. *)

Definition owns_identity life e :=
  life = Active e \/ exists t, life = Retired e t.

Inductive lifetime_reason a w code pc life v row op post : Prop :=
| InLifetime k stack :
    holds_all (phase_bounds a (lifetime_used life)) (lifetime_world w life) k v ->
    permitted (phase_bounds a (lifetime_used life)) (lifetime_world w life) v op stack ->
    check_saves (allocation_facts row) op = true ->
    post = AllocationRow (lifetime_used life)
      (recover_frame op (allocation_facts row) (propagate op stack k)) ->
    lifetime_reason a w code pc life v row op post
| AllocateOne name :
    life = Waiting -> op = Invoke name -> allocation_arguments a w name v ->
    post = AllocationRow true (allocation_reset (allocation_facts row)) ->
    lifetime_reason a w code pc life v row op post
| ReleaseOne e :
    owns_identity life e -> op = Invoke release_target ->
    nth_error code pc = Some release_instruction -> release_arguments a w e v ->
    post = AllocationRow true (release_reset (allocation_facts row)) ->
    lifetime_reason a w code pc life v row op post.

Lemma checked_release a w code life pc row op rt hs entry tick v :
  release_caller a w rt ->
  arrives rt hs entry (release_code code) (initial w) tick pc v ->
  lifetime_history rt hs entry code a w tick life ->
  has_result row = lifetime_used life ->
  holds_all (phase_bounds a (lifetime_used life)) (lifetime_world w life)
    (allocation_facts row) v ->
  release_call a code pc row op = true ->
  exists e, owns_identity life e /\ op = Invoke release_target /\
    nth_error code pc = Some release_instruction /\ release_arguments a w e v.
Proof.
  intros Caller Seen Past Phase Known Test.
  pose proof (proj1 (lifetime_layout _ _ _ _ _ _ _ _ Caller Past)) as Layout.
  pose proof (proj1 (caller_alloc _ _ _ Caller)) as Align.
  destruct life as [|e|e t].
  - destruct op; try discriminate. unfold release_call in Test.
    rewrite Phase in Test. rewrite !andb_true_iff in Test. destruct Test as ((_ & Bad) & _).
    discriminate.
  - destruct Past as (_ & Done & _).
    exists e. split; [now left|].
    exact (release_call_sound _ _ _ _ _ _ _ _ _ _ _ _ _ Done Layout eq_refl Align Seen Known Test).
  - destruct Past as (_ & earlier & addr & u & _ & (_ & Done & _) & _).
    exists e. split; [right; now exists t|].
    exact (release_call_sound _ _ _ _ _ _ _ _ _ _ _ _ _ Done Layout eq_refl Align Seen Known Test).
Qed.

Lemma release_accepted a w code cx life pc row op post rt hs entry tick v :
  release_caller a w rt ->
  arrives rt hs entry (release_code code) (initial w) tick pc v ->
  lifetime_history rt hs entry code a w tick life ->
  has_result row = lifetime_used life ->
  holds_all (phase_bounds a (lifetime_used life)) (lifetime_world w life)
    (allocation_facts row) v ->
  release_transfer a code cx pc row op = Some post ->
  lifetime_reason a w code pc life v row op post.
Proof.
  intros Caller Seen Past Phase Known Accepted.
  unfold release_transfer in Accepted. destruct (release_call _ _ _ _ _) eqn:Release.
  - injection Accepted as <-.
    destruct (checked_release _ _ _ _ _ _ _ _ _ _ _ _ Caller Seen Past Phase Known Release)
      as (e & Which & Op & Here & Args).
    exact (ReleaseOne _ _ _ _ _ _ _ _ _ e Which Op Here Args eq_refl).
  - unfold allocation_transfer in Accepted. cbv zeta in Accepted. rewrite Phase in Accepted.
    destruct (allocation_call _ _ _ _ _) eqn:Call.
    + destruct life; try discriminate. injection Accepted as <-.
      destruct (allocation_call_sound _ _ _ _ _ _ _ _ _ _ _ (caller_layout _ _ _ Caller)
        (proj1 (caller_alloc _ _ _ Caller)) Seen Known Call) as (name & Op & Args).
      exact (AllocateOne _ _ _ _ _ _ _ _ _ name eq_refl Op Args eq_refl).
    + destruct (with_saves _ _ _ _) as [after|] eqn:Ok; [|discriminate].
      injection Accepted as <-. destruct (with_saves_inv _ _ _ _ _ Ok) as (Saved & k & Step & ->).
      pose proof (proj1 (lifetime_layout _ _ _ _ _ _ _ _ Caller Past)) as Layout.
      destruct (approved_step_from _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Seen Known Step)
        as (stack & input & All & Permit & ->).
      exact (InLifetime _ _ _ _ _ _ _ _ _ input stack All Permit Saved eq_refl).
Qed.
