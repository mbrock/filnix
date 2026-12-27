(** A rejected pointer may carry the address of a real
    object. On a trap the IR leaves that object untouched.
    We show that the machine leaves every object untouched,
    even while it prepares the runtime failure report. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory Runtime Semantics.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt Amd64AuditWorld
  Amd64AuditCheck Amd64AuditABI Amd64AuditABIRun Amd64AuditArea
  Amd64Readback Amd64ReadbackRun Amd64ReadbackTrace Amd64ReadbackMemory
  Amd64ByteFamily Amd64ByteCertificate Amd64ByteSource Amd64ReadbackByte
  Amd64ByteIR Amd64ByteIRResult Amd64ByteIRCaller Amd64ByteIRSource
  Amd64AuditDecode Amd64AuditEffect Amd64AuditPermit Amd64AuditAccess
  Amd64ReadbackCheck Amd64ReadbackStep Amd64LocationPermission Amd64ByteAgreement
  Amd64ByteAttempt Amd64AuditLast Amd64Observation Amd64LocationDecision.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition same_payload w t :=
  forall x, payload_cell w x -> bytes t x = bytes (initial w) x.

Lemma denied_step n d w rt hs reason tick pc v name suffix args act t :
  0 <= d < 8 -> well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
  caller_check w = Some (RTrap reason) ->
  arrives rt hs byte_entry (byte_code n d) (initial w) tick pc v ->
  nth_error (byte_code n d) pc = Some (Ins name suffix args) ->
  procedure_step rt (hs tick pc) (Ins name suffix args) v = Some (act,t) ->
  same_payload w v -> same_payload w t.
Proof.
  intros Range Layout Poll Denied Seen At Step Before x Cell.
  destruct (byte_readback n d Range w rt hs Layout Poll tick pc v name suffix args Seen At)
    as (pre & op & post & Decode & _ & _ & Attempt & _).
  destruct (proj2 (byte_abi n d Range w rt hs Layout Poll tick pc v Seen) name suffix args At)
    as [[other [stack [Got [_ [_ Effects]]]]] _].
  rewrite Decode in Got. injection Got as <-.
  pose proof (proj1 (Effects _ _ Step)) as Effect.
  unfold readback_attempt in Attempt. unfold instruction_effect in Effect.
  rewrite <- (Before x Cell).
  destruct (touches op) as [|addr width need| | |] eqn:Touch; try contradiction.
  - now rewrite (proj2 Effect).
  - destruct Effect as [_ [_ Memory]]. destruct need.
    + now rewrite Memory.
    + apply Memory.
      pose proof (denied_byte_attempts n d w rt hs reason Range Layout Poll Denied
        _ _ _ _ _ _ _ _ _ _ Seen At Decode Touch) as Apart.
      assert (~ (effective_address addr v <= x < effective_address addr v + width)).
      { intro Hit. apply Apart. now exists x. }
      lia.
Qed.

Lemma denied_visit n d w rt hs reason tick pc v :
  0 <= d < 8 -> well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
  caller_check w = Some (RTrap reason) ->
  arrives rt hs byte_entry (byte_code n d) (initial w) tick pc v -> same_payload w v.
Proof.
  intros Range Layout Poll Denied Seen.
  induction Seen as [pc Entry|tick pc u name Seen IH At|
    tick pc u name suffix args dst t next Seen IH At Step Next].
  - intros x _. reflexivity.
  - exact IH.
  - exact (denied_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ Range Layout Poll Denied Seen At Step IH).
Qed.

(** ## The complete failure trace

    A completed instruction appears in the trace after
    execution. The only possible phases on denial precede
    the store, so the trace has no payload event. *)

Lemma denied_history n d w reason value stage :
  caller_check w = Some (RTrap reason) ->
  phase_holds byte_bounds (byte_query d) w (wrap S64 n) stage value ->
  phase_events (byte_query d) w stage = [].
Proof.
  intros Denied Known.
  assert (Absent : ~ word_written byte_bounds (byte_query d) w (wrap S64 n) value).
  { intro Word. pose proof (byte_store_grant _ _ _ _ Word). congruence. }
  destruct stage; try reflexivity.
  - contradiction.
  - exact (False_rect _ (Absent (proj1 Known))).
  - exact (False_rect _ (Absent (proj1 Known))).
Qed.

Theorem denied_exit n d w rt hs reason fuel why t trace :
  0 <= d < 8 -> well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
  caller_check w = Some (RTrap reason) ->
  run_loop fuel rt hs byte_entry (byte_code n d) (initial w) = Some (why,t,trace) ->
  same_payload w t /\ payload_trace (byte_code n d) (initial w) trace = [].
Proof.
  intros Range Layout Poll Denied Run. split.
  - destruct (run_loop_last _ _ _ _ _ _ _ _ _ Run)
      as (prefix & pc & v & name & suffix & args & _ & Seen & At & Step).
    pose proof (denied_visit _ _ _ _ _ _ _ _ _ Range Layout Poll Denied Seen) as Before.
    exact (denied_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ Range Layout Poll Denied Seen At Step Before).
  - destruct (readback_controls _ _ _ _ _ _ _ _ _ _ hs
      (byte_result_checked n d Range) Layout Poll) as [Empty Steps].
    destruct (project_run _ _ _ _ _ _ _ _ _ _ _ _ Empty Steps Run)
      as (stage & last & Known & Events & _).
    exact (eq_trans Events (denied_history _ _ _ _ _ _ Denied Known)).
Qed.
