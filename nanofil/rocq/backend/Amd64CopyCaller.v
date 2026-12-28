(** The IR and native calls start with the same pointer
    and the same count. The caller supplies the address in
    RDX, the capability in RCX and the count in R8. All
    bit patterns for the count have a meaning. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics Validate.
From Backend Require Import Amd64Word Amd64Machine Amd64Checks Amd64NativeHeap
  Amd64AuditWorld Amd64AuditArea Amd64AuditAccess Amd64PatchCode
  Amd64WordMoves Amd64MovesIR Amd64BufferCaller Amd64ByteAgreement
  Amd64CopyLoop Amd64CopyCode Amd64CursorLoopVisits Amd64CopyIRCount Amd64CopyIR.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition copy_input w := get_reg S64 R8 (initial w).

Definition copy_run n s d ms w fuel :=
  run_copy n s d ms (objects w) (buffer_argument w) (copy_input w) fuel.

Definition copy_after w ms :=
  copied_memory (buffer_base w) ms (objects w) (trip_number (copy_input w)).

Definition copy_observation n s d ms w memory' result :=
  match buffer_check n w with
  | Some (RVal _) => memory' = copy_after w (moves s d ms) /\ result = RetVoid
  | Some (RTrap why) => memory' = objects w /\ result = Trap why
  | _ => False
  end.

Lemma copy_frame_fits w : well_placed copy_bounds w -> well_placed patch_bounds_abi w.
Proof. exact (frame_fits_byte 88 w ltac:(lia)). Qed.

Lemma copy_input_range w : 0 <= copy_input w < size_modulus S64.
Proof. apply get_reg_range. Qed.

Theorem copy_observed n s d ms w fuel memory' result :
  valid (loop_module n s d ms) = Some true -> well_placed copy_bounds w ->
  trips_left (copy_input w) + 2 <= fuel ->
  (copy_run n s d ms w fuel memory' result <->
     copy_observation n s d ms w memory' result).
Proof.
  intros Valid Layout Enough. unfold copy_observation, copy_run.
  pose proof (copy_frame_fits _ Layout) as Fit.
  destruct (buffer_decision n w Fit) as [Pass|[why Denied]].
  - rewrite Pass. apply successful_copy; try assumption.
    + apply copy_input_range.
    + now apply buffer_allowed.
  - rewrite Denied. apply trapped_copy.
    + apply copy_input_range.
    + pose proof (decrement_trips _ (copy_input_range w)) as [Pos Value]. lia.
    + exact (get_reg_range S64 RDX (initial w)).
    + exact Denied.
Qed.

Theorem copy_terminates n s d ms w fuel :
  valid (loop_module n s d ms) = Some true -> well_placed copy_bounds w ->
  trips_left (copy_input w) + 2 <= fuel ->
  exists memory' result, copy_run n s d ms w fuel memory' result /\
    forall memory'' other,
      copy_run n s d ms w fuel memory'' other ->
      memory'' = memory' /\ other = result.
Proof.
  intros Valid Layout Enough.
  setoid_rewrite (copy_observed _ _ _ _ _ _ _ _ Valid Layout Enough).
  unfold copy_observation. destruct (buffer_decision n w (copy_frame_fits _ Layout)) as [Pass|[why Denied]].
  - rewrite Pass. eexists. eexists. split; [now split|auto].
  - rewrite Denied. eexists. eexists. split; [now split|auto].
Qed.
