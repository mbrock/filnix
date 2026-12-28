(** A failed buffer check skips every payload instruction.
    We follow the jump through the stores that link the frame
    into the thread record. The failure reporter receives the
    original pointer and the descriptor for this check. *)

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
  Amd64AuditABIRun Amd64AuditArea Amd64ReadbackCheck Amd64ByteDenial Amd64EmitWalk.
From Backend Require Import Amd64EmitWalkABI Amd64ByteFamily Amd64PatchBody
  Amd64PatchCode Amd64PatchEntry Amd64PatchPath Amd64EmitBuffer Amd64BufferCaller.
From Backend Require Import Amd64NativeHeap Amd64Access Amd64EmitSpan
  Amd64EmitPair Amd64BufferEntry.
From Backend Require Import Amd64BufferGuard Amd64EmitLinear Amd64FipStoreExit.
From Backend Require Import Amd64BufferExit Amd64LocationReporter
  Amd64AuditTable Amd64AuditSpans.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition buffer_origin := origin_label (cx_name patch_cx) "c".
Definition buffer_descriptor n := check_origin_label (cx_name patch_cx) (patch_kind n).
Definition buffer_report_ops n :=
  report_ops (cx_base patch_cx) buffer_origin (buffer_descriptor n).

Lemma buffer_report_at n body :
  let code := buffer_code n body in
  let pc := report_pc n body in
  decoded_at code pc (buffer_report_ops n) /\
  nth_error code (pc + List.length (buffer_report_ops n)) = Some report_call.
Proof.
  intros code pc.
  assert (At : skipn pc code = report_lines n ++ patch_tail n).
  { unfold code, pc, report_pc. rewrite buffer_pieces.
    rewrite <- Nat.add_assoc, <- !length_app, (app_assoc (buffer_main n body)),
      (app_assoc patch_prefix (buffer_main n body ++ patch_gap n)), skipn_app. rewrite skipn_all, Nat.sub_diag. reflexivity. }
  split.
  - apply decoded_range_at. unfold decoded_range. rewrite At. reflexivity.
  - rewrite <- nth_error_skipn, At. reflexivity.
Qed.

Lemma buffer_report_row n body rows :
  abi_table patch_bounds_abi (buffer_code n body) patch_entry patch_cx
    (buffer_table n rows) = true ->
  nth_error (buffer_table n rows) (report_pc n body) = Some (Some patch_ready).
Proof.
  unfold abi_table, check_control. rewrite !andb_true_iff, Nat.eqb_eq.
  intros ((Equal & _) & _).
  rewrite buffer_pieces in Equal. unfold buffer_table, pair_rows in Equal.
  rewrite !length_app, !blanks_length in Equal.
  assert (Same : List.length (buffer_main n body) = List.length (buffer_main_rows n rows)).
  { change (List.length (report_lines n)) with (List.length (report_rows n)) in Equal. lia. }
  pose proof (second_placed (blanks patch_prefix) (buffer_main_rows n rows)
    (blanks (patch_gap n)) (report_rows n) (blanks (patch_tail n))) as At.
  rewrite !blanks_length, <- Same in At. exact (proj1 At).
Qed.


Lemma buffer_report_inputs w v :
  well_placed patch_bounds_abi w -> byte_frame w v ->
  holds_all patch_bounds_abi w patch_ready v -> report_inputs w v.
Proof.
  intros Layout Frame Known. split; [exact Frame|].
  split.
  - destruct (byte_stack_range _ Layout) as (Lo & Hi).
    unfold effective_address. cbn [address_base address_displacement].
    rewrite (proj2 Frame), wrap_small by lia.
    replace (sp w - 8 + -8) with (get_reg S64 RSP (initial w) + -16) by (unfold sp; lia).
    rewrite (known_slot_sound _ _ _ (-16) (Origin RDI 0)
      (proj1 (proj2 Known)) eq_refl), input_word. reflexivity.
  - exact (conj (known_input _ _ _ _ RAX RDX Known eq_refl)
                (known_input _ _ _ _ RCX RCX Known eq_refl)).
Qed.

Definition buffer_linked rt n descriptor :=
  (exists origin, symbol_address rt buffer_origin = Some origin) /\
  symbol_address rt (buffer_descriptor n) = Some descriptor.

(** ## Running the handler

    We need the linker to supply the two record addresses.
    The frame and thread assumptions already give us every
    memory location the handler needs. *)

Theorem buffer_failure_run n body rows w rt hs reason descriptor :
  let code := buffer_code n body in
  0 < n < 2 ^ 31 -> symbolic_labels body = [] ->
  abi_table patch_bounds_abi code patch_entry patch_cx (buffer_table n rows) = true ->
  well_placed patch_bounds_abi w -> frame_ready 72 w ->
  poll_contract patch_bounds_abi w rt -> buffer_linked rt n descriptor ->
  buffer_check n w = Some (RTrap reason) ->
  exists fuel t tr,
    run_loop fuel rt hs patch_entry code (initial w) = Some (AccessFailure,t,tr) /\
    byte_report_arguments w descriptor t /\ same_payload w t /\
    payload_trace code (initial w) tr = [].
Proof.
  intros code Size Plain Checked Layout Ready Poll ((origin & Origin) & Descriptor) Denied.
  assert (Decision : access_decision (buffer_check n w) = Some false).
  { now rewrite Denied. }
  destruct (buffer_branch n body rows w rt hs false Size Plain Checked Layout Ready Poll Decision)
    as (tick & v & Path & Payload & Frame & _).
  pose proof (ArriveEntry rt hs patch_entry code (initial w) 5
    (proj1 (buffer_prefix _ _))) as Start.
  pose proof (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ Path Start) as Seen.
  pose proof (known_at _ _ _ _ _ _ _ _ _ _ _ _ Checked Layout Poll Seen
    (buffer_report_row n body rows Checked)) as Known.
  pose proof (buffer_report_inputs _ _ Layout Frame Known) as Inputs.
  destruct (report_sequence w rt hs tick (report_pc n body) v (cx_base patch_cx)
    buffer_origin (buffer_descriptor n) origin descriptor ltac:(vm_compute; split; congruence)
    Layout (ready_frame _ Ready) Inputs Origin Descriptor) as (t & Run & Args).
  destruct (buffer_report_at n body) as (Decode & Call).
  assert (Quiet : Forall (fun op => auxiliary op = true) (buffer_report_ops n)).
  { repeat constructor. }
  destruct (auxiliary_walk _ _ _ _ _ _ _ _ _ _ _ _ _ Checked Layout Poll
    Seen Decode Quiet Run Payload) as (End & Kept).
  destruct (walk_stop _ _ _ _ _ _ _ _ _ _ _ Fail AccessFailure t
    (walk_join _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path End) Call eq_refl eq_refl eq_refl)
    as (fuel & tr & Stop & Events).
  exists fuel,t,tr. split; [exact (buffer_runner _ _ _ _ _ _ _ _ _ Plain Stop)|].
  exact (conj Args (conj Kept Events)).
Qed.
