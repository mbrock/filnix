(** The first check can reject the pointer even
    though the IR passes validation. The machine
    then reports both halves of the original
    argument and the descriptor for this check.
    It has attempted no access to object data. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Labels Amd64Procedure Amd64ProcedureFlow
  Amd64ProcedureLoop Amd64LoopAttempt Amd64LoopTrace Amd64Observation
  Amd64AuditDecode Amd64AuditDecodeProof Amd64ReadbackTrace.
From Backend Require Import Layout EmitInst Amd64Checks Amd64Guarded Amd64LoopGuard
  Amd64AuditDecodedRange Amd64AuditGuardArrival Amd64LocationEntry.
From Backend Require Import Amd64AuditWorld Amd64AuditState Amd64AuditFacts
  Amd64AuditClaims Amd64AuditRegisters Amd64AuditEffect Amd64AuditAccess
  Amd64AuditPermit Amd64AuditCheck Amd64AuditControl Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditArea Amd64ReadbackCheck Amd64ByteDenial Amd64EmitWalk
  Amd64EmitWalkABI Amd64Poll Amd64EmitPrepared Amd64EmitPrivate Amd64EmitAttempts.
From Backend Require Import Amd64WordMoves Amd64CopyBody Amd64CopyCode Amd64CopyEntry
  Amd64CopyBackedge Amd64CopyPositions Amd64BufferCaller Amd64CopyCaller Amd64EmitResume
  Amd64PatchBody Amd64EmitLinear Amd64EmitSpan Amd64BufferGuard Amd64CopyGuard Amd64CopyStart
  Amd64PatchEntry Amd64LocationReporter Amd64CopyBranch.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition copy_descriptor n := check_origin_label (cx_name copy_cx) (patch_kind n).

Definition access_report_ops name :=
  [Ordinary (IMov S64 (SReg RAX) RDI);
   Ordinary (IMov S64 (SReg RCX) RSI);
   Rip name RDX].

Definition copy_report_ops n := access_report_ops (copy_descriptor n).

Lemma copy_report_at n ms :
  let pc := (turn_pc ms + 32)%nat in
  decoded_at (copy_listing n ms) pc (copy_report_ops n) /\
  nth_error (copy_listing n ms) (pc + List.length (copy_report_ops n)) = Some report_call.
Proof.
  intro pc. split.
  - apply decoded_suffix. reflexivity.
  - unfold pc. rewrite <- Nat.add_assoc, line_suffix. reflexivity.
Qed.

(** We retain the history before the failed
    check. The reporter consumes the actual
    checked pointer, which can differ from
    the original argument. *)
Definition reported_failure code w rt hs name addr events :=
  forall descriptor, symbol_address rt name = Some descriptor ->
    exists t tr,
      completes rt hs copy_entry code (initial w) AccessFailure t tr /\
      reported_pointer addr (root_word w RCX) descriptor t /\ same_payload w t /\
      payload_trace code (initial w) tr = events /\
      ordered_attempts rt hs copy_entry code (initial w) events.

Lemma run_report a code w rt hs name addr events tick pc v :
  prepared_call a code copy_entry w rt ->
  unique_labels code = true -> label_pc code copy_entry = Some 5%nat ->
  walk rt hs code 0 5 (initial w) events tick pc v ->
  same_payload w v -> get_reg S64 RAX v = addr -> get_reg S64 RCX v = root_word w RCX ->
  decoded_at code pc (access_report_ops name) ->
  nth_error code (pc + List.length (access_report_ops name)) = Some report_call ->
  reported_failure code w rt hs name addr events.
Proof.
  intros Call Unique Entry Path Bytes Addr Root Decode Stop descriptor Descriptor.
  pose proof (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ Path
    (ArriveEntry rt hs copy_entry code (initial w) 5 Entry)) as Seen.
  destruct (report_pointer addr (root_word w RCX) rt hs tick pc v _ _ Addr Root Descriptor)
    as (t & Run & Args).
  assert (Aux : Forall (fun op => auxiliary op = true) (access_report_ops name)) by repeat constructor.
  destruct (prepared_walk _ _ _ _ _ _ _ _ _ _ _ Call Seen Decode Aux Run) as [End Same].
  destruct (walk_stop _ _ _ _ _ _ _ _ _ _ _ Fail AccessFailure t
    (walk_after Path End) Stop eq_refl eq_refl eq_refl)
    as (fuel & tr & Result & Events).
  assert (Finished : completes rt hs copy_entry code (initial w) AccessFailure t tr).
  { apply run_completes with fuel. unfold run_loop. now rewrite Unique, Entry. }
  exists t,tr. split; [exact Finished|]. split; [exact Args|]. split.
  - exact (payload_then _ _ _ _ Bytes Same).
  - split; [exact Events|]. rewrite <- Events. exact (proj2 (proj2 (proj2 Finished))).
Qed.

Definition copy_denied n code w rt hs :=
  reported_failure code w rt hs (copy_descriptor n) (buffer_base w) [].

Theorem run_copy_denied n ms w rt hs why :
  checked_copy n ms w rt -> copy_linked rt ->
  buffer_check n w = Some (RTrap why) ->
  copy_denied n (copy_listing n ms) w rt hs.
Proof.
  intros Checked Linked Denied.
  pose proof (copy_begin n ms w rt hs) as Begin.
  destruct (copy_enter _ _ _ _ hs Checked Linked) as (u & Start & Bytes & _).
  assert (Decision : access_decision (buffer_check n w) = Some false) by now rewrite Denied.
  destruct (copy_test _ _ _ _ _ _ _ _ Checked
    (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ Start Begin) Decision)
    as (k & v & Test & Data & _ & _ & Addr & Root).
  destruct (copy_report_at n ms) as [Decode Stop].
  exact (run_report _ _ _ _ _ (copy_descriptor n) _ _ _ _ _ (copy_prepared _ _ _ _ Checked)
    (copy_unique n ms) (proj1 (copy_at_front n ms)) (walk_before Start Test)
    (payload_then _ _ _ _ Bytes Data) Addr Root Decode Stop).
Qed.
