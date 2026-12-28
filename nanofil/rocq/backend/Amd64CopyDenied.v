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

Definition copy_report_ops n :=
  [Ordinary (IMov S64 (SReg RAX) RDI);
   Ordinary (IMov S64 (SReg RCX) RSI);
   Rip (copy_descriptor n) RDX].

Lemma copy_report_at n ms :
  let pc := (turn_pc ms + 32)%nat in
  decoded_at (copy_listing n ms) pc (copy_report_ops n) /\
  nth_error (copy_listing n ms) (pc + List.length (copy_report_ops n)) = Some report_call.
Proof.
  intro pc. split.
  - apply decoded_suffix. reflexivity.
  - unfold pc. rewrite <- Nat.add_assoc, line_suffix. reflexivity.
Qed.

Definition copy_denied n code w rt hs :=
  forall descriptor, symbol_address rt (copy_descriptor n) = Some descriptor ->
    exists t tr,
      completes rt hs copy_entry code (initial w) AccessFailure t tr /\
      byte_report_arguments w descriptor t /\ same_payload w t /\
      payload_trace code (initial w) tr = [] /\
      ordered_attempts rt hs copy_entry code (initial w) [].

Theorem run_copy_denied n ms w rt hs why :
  checked_copy n ms w rt -> copy_linked rt ->
  buffer_check n w = Some (RTrap why) ->
  copy_denied n (copy_listing n ms) w rt hs.
Proof.
  intros Checked Linked Denied descriptor Descriptor.
  pose proof (copy_begin n ms w rt hs) as Begin.
  destruct (copy_enter _ _ _ _ hs Checked Linked) as (u & Start & Bytes & _).
  assert (Decision : access_decision (buffer_check n w) = Some false) by now rewrite Denied.
  destruct (copy_test _ _ _ _ _ _ _ _ Checked
    (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ Start Begin) Decision)
    as (k & v & Test & Data & _ & _ & Addr & Root).
  pose proof (walk_before Start Test) as Path.
  pose proof (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ Path Begin) as Seen.
  destruct (report_moves w rt hs k (turn_pc ms + 32) v _ _ Addr Root Descriptor)
    as (t & Run & Args).
  destruct (copy_report_at n ms) as [Decode Stop].
  assert (Aux : Forall (fun op => auxiliary op = true) (copy_report_ops n)) by repeat constructor.
  destruct (prepared_walk _ _ _ _ _ _ _ _ _ _ _ (copy_prepared _ _ _ _ Checked)
    Seen Decode Aux Run) as [End Same].
  destruct (walk_stop _ _ _ _ _ _ _ _ _ _ _ Fail AccessFailure t
    (walk_before Path End) Stop eq_refl eq_refl eq_refl)
    as (fuel & tr & Result & Events).
  assert (Finished : completes rt hs copy_entry (copy_listing n ms) (initial w) AccessFailure t tr).
  { apply run_completes with fuel. unfold run_loop.
    now rewrite copy_unique, (proj1 (copy_at_front n ms)). }
  exists t,tr. split; [exact Finished|]. split; [exact Args|]. split.
  - exact (payload_then _ _ _ _ (payload_then _ _ _ _ Bytes Data) Same).
  - split; [exact Events|]. rewrite <- Events. exact (proj2 (proj2 (proj2 Finished))).
Qed.
