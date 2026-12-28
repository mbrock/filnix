(** We run the allocation analysis with the rule for
    [free] and independently check the resulting table.
    The proof covers all visits to the original code,
    including an access that faults before a successor
    state exists. *)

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
  Amd64ReleaseModel Amd64ReleaseCall Amd64ReleaseHistory Amd64ReleaseTransfer Amd64ReleaseAfter
  Amd64AuditControl Amd64AuditEffect.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition release_table a code entry cx :=
  check_control (release_code code) entry allocation_start_row allocation_weaker
    (release_transfer a code cx).

Definition release_rows rounds a code entry cx :=
  infer_table rounds (release_code code) entry allocation_start_row allocation_weaker
    (release_transfer a code cx) allocation_common.

Definition audit_release rounds a code entry cx :=
  negb (existsb (gpr_eqb RAX) (root_registers a)) &&
  release_table a code entry cx (release_rows rounds a code entry cx).

Lemma release_checked rounds a code entry cx :
  audit_release rounds a code entry cx = true ->
  ~ In RAX (root_registers a) /\
  release_table a code entry cx (release_rows rounds a code entry cx) = true.
Proof.
  unfold audit_release. rewrite andb_true_iff, negb_true_iff.
  intros [Free Good]. split; [|exact Good]. intro InUse.
  assert (existsb (gpr_eqb RAX) (root_registers a) = true).
  { apply existsb_exists. exists RAX. now split. }
  congruence.
Qed.

Definition lifetime_certified a code cx table pc row :=
  certified_line (release_code code) allocation_weaker (release_transfer a code cx)
    table pc row = true.

Lemma lifetime_edge a code entry cx table pc row :
  release_table a code entry cx table = true ->
  checked_edge allocation_weaker table row (Some pc) = true ->
  exists pre, allocation_weaker row pre = true /\ lifetime_certified a code cx table pc pre.
Proof.
  intros Checked Edge. destruct (edge_accepted _ _ _ _ Edge) as (pre & Slot & Fits).
  exists pre. split; [exact Fits|]. exact (certified_at _ _ _ _ _ _ _ _ Checked Slot).
Qed.

(** ## Reaching a row

    The same edge check applies to branches, loops and
    fallthrough. We retain the history across an edge
    even when the join drops some of the known facts. *)

Theorem release_reached rt hs entry code a w cx table :
  release_caller a w rt -> release_table a code entry cx table = true ->
  forall tick pc v, release_arrives rt hs entry code (initial w) tick pc v ->
  exists row, lifetime_holds rt hs entry code a w tick row v /\
    lifetime_certified a code cx table pc row.
Proof.
  intros Caller Checked.
  assert (Enter : forall tick row pc v,
    lifetime_holds rt hs entry code a w tick row v ->
    checked_edge allocation_weaker table row (Some pc) = true ->
    exists pre, lifetime_holds rt hs entry code a w tick pre v /\
      lifetime_certified a code cx table pc pre).
  { intros tick row pc v Valid Edge.
    destruct (lifetime_edge _ _ _ _ _ _ _ Checked Edge) as (pre & Fits & Certified).
    exists pre. split; [eapply lifetime_weaker; eassumption|exact Certified]. }
  intros tick pc v Visit. apply release_seen in Visit. induction Visit as
    [pc Entry|tick pc u name Seen IH At|tick pc u name suffix args dst t next Seen IH At Step Next].
  - apply (Enter _ allocation_start_row).
    + exists Waiting. split; [reflexivity|]. split; [exact I|apply starts_sound].
    + unfold release_table, check_control in Checked.
      rewrite Entry, !andb_true_iff in Checked. exact (proj2 (proj1 Checked)).
  - destruct IH as (row & Holds & Certified). apply (Enter _ row); [exact Holds|].
    exact (certified_label _ _ _ _ _ _ _ Certified At).
  - destruct IH as (row & (life & Phase & Past & Known) & Certified).
    destruct (certified_instruction _ _ _ _ _ _ _ _ _ Certified At)
      as (op & post & Decode & Accepted & Edges).
    pose proof (release_accepted _ _ _ _ _ _ _ _ _ _ _ _ _ _ Caller Seen Past Phase
      Known Accepted) as Reason.
    rewrite (audit_decode_sound rt _ _ _ _ Decode) in Step.
    apply (Enter _ post).
    + eapply release_after; eassumption.
    + rewrite <- Next. apply Edges. exact (continues_to _ _ _ _ _ _ Step).
Qed.

Lemma release_return rt h code a w pc hs entry tick life v row op post target t :
  release_caller a w rt -> lifetime_history rt hs entry code a w tick life ->
  holds_all (phase_bounds a (lifetime_used life)) (lifetime_world w life)
    (allocation_facts row) v ->
  lifetime_reason a w code pc life v row op post ->
  audit_step rt h op v = Some (Stop (Returned target),t) ->
  extends_restored a w target t.
Proof.
  intros [Layout _ _ _ Free] Past Known Reason Step.
  destruct Reason as [k stack All Permit Saved _|name _ -> _ _|e _ -> _ _ _].
  - pose proof (checked_return _ _ _ _ _ _ _ _ _ Known Saved Step) as Restored.
    destruct life as [|e|e u].
    + destruct Restored as [Safe Target Stack Registers].
      constructor; [now apply intact_extends|exact Target|exact Stack|exact Registers].
    + destruct Past as ((Before & _) & Done & _).
      exact (enlarged_restored _ _ _ _ _ Layout Before Done Free Restored).
    + destruct Past as (Before & earlier & addr & s & _ & (_ & Done & _) & _).
      exact (released_restored _ _ _ _ _ _ Done Free Before Restored).
  - cbn [audit_step] in Step. destruct (call_helper _ _ _); discriminate.
  - cbn [audit_step] in Step. destruct (call_helper _ _ _); discriminate.
Qed.
