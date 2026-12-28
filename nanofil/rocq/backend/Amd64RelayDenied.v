(** A relay has separate failure labels for the
    load and the store. A failed store check
    reports the shifted address. In that case
    we also prove that the earlier load was the
    only payload access the machine attempted. *)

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
  Amd64CopyStart Amd64CountedNative Amd64FipStoreExit Amd64Overlay Amd64RelayFuse
  Amd64RelayLayout Amd64RelayBody Amd64RelayCode Amd64RelayEntry Amd64RelayGuard
  Amd64RelayPositions Amd64RelayPrepared Amd64RelayStart Amd64BufferImage
  Amd64EmitSpan Amd64BufferGuard Amd64PatchBody Amd64PatchCode Amd64Access Amd64NativeHeap
  Amd64TwinValid Amd64RelayPermission Amd64RelayCaller Amd64RelayBranch Amd64MoveRegisters
  Regs Amd64AllocatedHome Amd64EmitLinear Amd64EmitReuse Amd64MovesIR Amd64CopyTrips Amd64RelayData Amd64CopyPoll Amd64MovesFault Amd64RelayTrips Amd64PatchEntry Amd64LocationReporter Amd64CopyDenied.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition relay_descriptor need :=
  check_origin_label (cx_name copy_cx)
    (match need with Read => read_kind | Write => patch_kind 8 end).

Definition relay_report_pc inline side ws need :=
  (relay_turn_pc inline side ws + match need with Read => 32 | Write => 38 end)%nat.

Lemma relay_report_at inline d side ws need :
  let pc := relay_report_pc inline side ws need in
  let code := relay_listing inline d side ws in
  let ops := access_report_ops (relay_descriptor need) in
  decoded_at code pc ops /\
  nth_error code (pc + List.length ops) = Some report_call.
Proof.
  intros pc code ops. unfold pc, code, relay_report_pc. split.
  - apply relay_decoded_at. unfold ops. destruct inline, need; vm_compute; reflexivity.
  - rewrite <- Nat.add_assoc, relay_line_at. unfold ops.
    destruct inline, need; vm_compute; reflexivity.
Qed.

Definition relay_denied code w rt hs d need :=
  let addr := match need with
              | Read => buffer_base w
              | Write => raw_address (buffer_base w) d
              end in
  let events := match need with
                | Read => []
                | Write => [move_event w relay_fetch]
                end in
  reported_failure code w rt hs (relay_descriptor need) addr events.

Theorem run_relay_read_denied inline d side ws w rt hs why :
  checked_relay inline d side ws w rt -> copy_linked rt ->
  relay_check_read w = Some (RTrap why) ->
  relay_denied (relay_listing inline d side ws) w rt hs d Read.
Proof.
  intros Checked Linked Denied.
  destruct (relay_enter _ _ _ _ _ _ hs Checked Linked) as (u & Start & Same & _).
  assert (Pass : access_decision (relay_check_read w) = Some false) by now rewrite Denied.
  destruct (relay_read_branch _ _ _ _ _ _ _ _ _ _ Checked
    (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ Start (relay_begin inline d side ws w rt hs)) Pass)
    as (k & v & Test & Bytes & _ & Addr & Root).
  destruct (relay_report_at inline d side ws Read) as [Decode Stop].
  exact (run_report _ _ _ _ _ (relay_descriptor Read) _ _ _ _ _
    (relay_prepared _ _ _ _ _ _ Checked) (relay_unique inline d side ws)
    (proj1 (relay_at_front inline d side ws)) (walk_before Start Test)
    (payload_then _ _ _ _ Same Bytes) Addr Root Decode Stop).
Qed.

Theorem run_relay_write_denied inline d side ws w rt hs why :
  checked_relay inline d side ws w rt -> copy_linked rt ->
  relay_check_read w = Some ok -> move_mapped w relay_fetch ->
  relay_check_write w d = Some (RTrap why) ->
  relay_denied (relay_listing inline d side ws) w rt hs d Write.
Proof.
  intros Checked Linked Load Mapped Denied.
  destruct (relay_enter _ _ _ _ _ _ hs Checked Linked) as (u & Start & Same & _).
  assert (Pass : access_decision (relay_check_write w d) = Some false) by now rewrite Denied.
  pose proof (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ Start
    (relay_begin inline d side ws w rt hs)) as Seen.
  destruct (relay_to_store _ _ _ _ _ _ _ _ _ False (objects w) _ Checked Seen
    Load Mapped (fun H => False_rect _ H) Pass)
    as (k & v & Test & Bytes & _ & _ & _ & Addr & Root).
  destruct (relay_report_at inline d side ws Write) as [Decode Stop].
  exact (run_report _ _ _ _ _ (relay_descriptor Write) _ _ _ _ _
    (relay_prepared _ _ _ _ _ _ Checked) (relay_unique inline d side ws)
    (proj1 (relay_at_front inline d side ws)) (walk_before Start Test)
    (payload_then _ _ _ _ Same Bytes) Addr Root Decode Stop).
Qed.
