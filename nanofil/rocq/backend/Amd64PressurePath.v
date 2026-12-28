(** We find the control points of the byte procedure
    with seven extra live values. The checks cover
    the lines between those points, including the
    spill of the result and all the callee saves.

    A wide literal adds a move before the store.
    A zero displacement removes an addition before
    the byte load. Both choices move the failure
    handler in the emitted file. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Checks Amd64Access Amd64Flow Amd64Labels
  Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt Amd64LoopGuard
  Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditSpans
  Amd64AuditWorld Amd64AuditLines Amd64AuditDecode Amd64AuditDecodedRange
  Amd64AuditCheck Amd64AuditEffect Amd64AuditABIRun Amd64AuditArea
  Amd64Location Amd64LocationSpills Amd64LocationByte Amd64LocationPermission
  Amd64LocationDecision Amd64LocationEntry Amd64LocationReporter
  Amd64ByteFamily Amd64ByteCertificate Amd64PressureFamily
  Amd64PressureLocations Amd64PressureCertificate Amd64CursorProgress
  Amd64CursorByteProgress Amd64FrameProgress.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition spilled_leave_pc form d := (spilled_load_pc form d + 17)%nat.
Definition spilled_failure_pc form d := (spilled_leave_pc form d + 12)%nat.

Definition spilled_pair_at table pc :=
  match nth_error table pc with
  | Some (Some k) =>
      has_origin (Origin RDX 0) (known_reg (words k) RAX) &&
      has_origin (Origin RCX 0) (known_reg (words k) RCX)
  | _ => false
  end.

Definition spilled_moves :=
  [Ordinary (IMov S64 (SReg RAX) RDI);
   Ordinary (IMov S64 (SReg RCX) RSI);
   Rip byte_descriptor RDX].

(** ## The lines between transfers

    We compare the prologue and the final argument moves
    with explicit decoded instructions. The other stretches
    of ordinary code can use any instructions accepted by
    the frame test. *)

Lemma spilled_start form d :
  let code := spilled_template form d in
  0 <= d < 8 ->
  unique_labels code = true /\
  label_pc code byte_entry = Some 5%nat /\
  decoded_range code 5 (enter_frame_ops 136) /\
  frame_lines code 10 29 = true /\
  placed_at code 29 byte_guard /\
  label_pc code (failure_label_aligned byte_context 8 Write 1) =
    Some (spilled_failure_pc form d).
Proof.
  intros code Range. subst code. rewrite <- instructions_at_spec.
  destruct form as [i|i]; each_byte d Range; vm_compute; now repeat split.
Qed.

Lemma spilled_store_progress form d :
  fits_store form = true -> 0 <= d < 8 ->
  progress_at (spilled_template form d) (spilled_store_pc form) = Some word_destination.
Proof.
  intros Fits Range. destruct form as [i|i].
  - destruct (store_decode _ Fits) as (name & suffix & args & Here & Dec).
    unfold progress_at. cbn [spilled_store_pc].
    rewrite spilled_position, Here, Dec.
    cbn [store_opcode falls_through]. cbn [fits_store] in Fits. now rewrite Fits.
  - each_byte d Range; vm_compute; reflexivity.
Qed.

Lemma spilled_success_path form d :
  let code := spilled_template form d in
  let store := spilled_store_pc form in
  let load := spilled_load_pc form d in
  let leave := spilled_leave_pc form d in
  0 <= d < 8 ->
  spilled_pair_at (spilled_certificate form d) store = true /\
  frame_lines code (S store) load = true /\
  progress_at code load = Some byte_source_operand /\
  frame_lines code (S load) leave = true /\
  nth_error code leave = Some (Ins "leave" None []) /\
  nth_error code (S leave) = Some (Ins "ret" None []).
Proof.
  intros code store load leave Range. subst code store load leave.
  destruct form as [i|i]; each_byte d Range; vm_compute; now repeat split.
Qed.

Lemma spilled_failure_path form d :
  let code := spilled_template form d in
  let fail := spilled_failure_pc form d in
  0 <= d < 8 ->
  frame_lines code fail (fail+3) = true /\
  decoded_range code (fail+3) [Rip byte_origin RDX] /\
  frame_lines code (fail+4) (fail+7) = true /\
  spilled_pair_at (spilled_certificate form d) (fail+7) = true /\
  decoded_range code (fail+7) spilled_moves /\
  nth_error code (fail+10) = Some byte_reporter.
Proof.
  intros code fail Range. subst code fail.
  destruct form as [i|i]; each_byte d Range; vm_compute; now repeat split.
Qed.

(** ## Applying the certificate

    The same ABI table justifies the entry and both
    continuations of the guard. We query its register
    facts at the store and again before moving the
    arguments to the reporter. *)

Definition spilled_ready w := frame_ready (stack_depth pressure_bounds) w.

Lemma spilled_segments n d w rt hs tick first stop v :
  0 <= d < 8 -> well_placed pressure_bounds w -> poll_contract pressure_bounds w rt ->
  spilled_ready w ->
  arrives rt hs byte_entry (spilled_code n d) (initial w) tick first v ->
  frame_lines (spilled_code n d) first stop = true ->
  exists k t, arrives rt hs byte_entry (spilled_code n d) (initial w) k stop t.
Proof.
  intros Range Layout Poll Ready Seen Test.
  exact (frame_progress _ _ _ _ _ _ _ _ _ _ (spilled_abi n d Range)
    (abi_table_areas _ _ _ _ _ (spilled_checked _ _ (store_fits n) Range))
    Layout Poll Ready Seen Test).
Qed.

Lemma pair_inputs_from_table a table code entry w rt hs tick pc v :
  location_table a code entry table ->
  well_placed a w -> poll_contract a w rt ->
  arrives rt hs entry code (initial w) tick pc v ->
  spilled_pair_at table pc = true ->
  get_reg S64 RAX v = get_reg S64 RDX (initial w) /\
  get_reg S64 RCX v = get_reg S64 RCX (initial w).
Proof.
  intros Rows Layout Poll Seen Row.
  destruct (Rows _ _ _ Layout Poll _ _ _ Seen) as (k & At & _ & Valid & _).
  unfold spilled_pair_at in Row. rewrite At in Row.
  rewrite andb_true_iff, !has_origin_eq in Row. destruct Row as [Address Root].
  rewrite (holds_reg _ _ _ Valid _ _ Address), (holds_reg _ _ _ Valid _ _ Root), !input_word.
  now split.
Qed.

Lemma spilled_pair_inputs n d w rt hs tick pc v :
  0 <= d < 8 -> well_placed pressure_bounds w -> poll_contract pressure_bounds w rt ->
  arrives rt hs byte_entry (spilled_code n d) (initial w) tick pc v ->
  spilled_pair_at (spilled_certificate (choose_store n) d) pc = true ->
  get_reg S64 RAX v = get_reg S64 RDX (initial w) /\
  get_reg S64 RCX v = get_reg S64 RCX (initial w).
Proof.
  intro Range.
  exact (pair_inputs_from_table _ _ _ _ w rt hs tick pc v
    (abi_location_table _ _ _ _ _ (spilled_checked _ _ (store_fits n) Range))).
Qed.
