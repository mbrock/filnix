(** We compare two executions of the same store and
    byte load. One function keeps the pointer in a
    register. The other spills both the address and
    the result. The declarations of the IR functions,
    their frames and their emitted code all differ.

    When the functions return, they agree on the
    value, the object memory and the sequence of
    object accesses. We also account for attempts
    that never complete. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory Validate Runtime Semantics.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile Amd64Compiled
  Amd64Word Amd64Memory Amd64Machine Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditAccess Amd64AuditCheck Amd64AuditSafety Amd64AuditArea
  Amd64ReadbackRun Amd64ReadbackTrace Amd64ByteFamily Amd64ByteSource Amd64ByteIR
  Amd64ByteIRCaller Amd64ByteIRSource Amd64ByteAgreement Amd64ByteAttempt
  Amd64ReadbackAlternate Amd64LocationSpills Amd64PressureFamily Amd64PressureIR
  Amd64PressureCertificate Amd64PressureReadback.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The additional stack accesses

    The compiler stores the result in the current
    frame before the remaining additions. The proof
    of the attempted object operations excludes this
    stack store by its physical address. *)

Theorem spilled_attempts n d w rt hs :
  0 <= d < 8 -> well_placed pressure_bounds w -> poll_contract pressure_bounds w rt ->
  exact_attempts d (spilled_code n d) w rt hs.
Proof.
  intros Range Layout Poll tick pc v name suffix args op addr width need.
  exact (validated_byte_attempt 136 40 n d _ _ _ _ w rt hs tick pc v name suffix args op addr width need
    (spilled_result_checked n d Range) Layout Poll).
Qed.

Theorem spilled_denial n d w rt hs reason :
  0 <= d < 8 -> well_placed pressure_bounds w -> poll_contract pressure_bounds w rt ->
  caller_check w = Some (RTrap reason) ->
  no_object_attempt (spilled_code n d) w rt hs.
Proof.
  intros Range Layout Poll Denied tick pc v name suffix args op addr width need
    Seen At Decode Touch Overlap.
  destruct (spilled_attempts n d w rt hs Range Layout Poll
    _ _ _ _ _ _ _ _ _ _ Seen At Decode Touch Overlap) as [_ [Permitted _]].
  change (caller_check w = Some ok) in Permitted. congruence.
Qed.

(** ## Comparing the results

    We instantiate the same validation theorem with
    a larger stack and a different location for the
    literal. The IR equivalence then supplies a run of
    the function that actually required the spills. *)

Theorem spilled_return n d w rt hs fuel target t trace :
  0 <= d < 8 -> well_placed pressure_bounds w -> poll_contract pressure_bounds w rt ->
  run_loop fuel rt hs byte_entry (spilled_code n d) (initial w) = Some (Returned target,t,trace) ->
  byte_agreement n d (spilled_code n d) w target t trace /\
  byte_source_run (spilled_source n d) (objects w) (byte_argument w) (byte_after n w)
    (Ret (WInt (get_reg S32 RDX t))).
Proof.
  intros Range Layout Poll Run.
  pose proof (validated_return_at 136 40 n d _ _ _ _ _ _ _ _ _ _ _ ltac:(lia)
    (spilled_result_checked n d Range) Layout Poll Run) as Agree.
  split; [exact Agree|].
  apply (proj2 (spilled_equivalent _ _ _ _ _ Range (frame_fits_byte 136 w ltac:(lia) Layout))).
  exact (byte_ir_run _ _ _ _ _ _ _ Agree).
Qed.

Theorem spilling_preserves n d w rt hs fuel target t tr rt' hs' fuel' target' t' tr' :
  0 <= d < 8 -> well_placed pressure_bounds w ->
  poll_contract byte_bounds w rt -> poll_contract pressure_bounds w rt' ->
  run_loop fuel rt hs byte_entry (byte_code n d) (initial w) = Some (Returned target,t,tr) ->
  run_loop fuel' rt' hs' byte_entry (spilled_code n d) (initial w) = Some (Returned target',t',tr') ->
  get_reg S32 RDX t = get_reg S32 RDX t' /\
  payload_trace (byte_code n d) (initial w) tr =
    payload_trace (spilled_code n d) (initial w) tr' /\
  forall x, payload_cell w x -> bytes t x = bytes t' x.
Proof.
  intros Range Layout Poll Poll' First Second.
  pose proof (compiled_byte_return n d _ _ _ _ _ _ _ Range
    (frame_fits_byte 136 w ltac:(lia) Layout) Poll First) as A.
  destruct (spilled_return n d _ _ _ _ _ _ _ Range Layout Poll' Second) as [B _].
  split.
  - now rewrite (byte_answer _ _ _ _ _ _ _ A), (byte_answer _ _ _ _ _ _ _ B).
  - split.
    + now rewrite (byte_traffic _ _ _ _ _ _ _ A), (byte_traffic _ _ _ _ _ _ _ B).
    + exact (agreeing_payload _ _ _ _ _ _ _ _ _ _ _ A B).
Qed.

(** ## Ordinary lowering with spills

    We recover the emitted function from the source
    and discharge the certificate checks. The guarantee
    about attempts also applies when the machine stops
    before the return. *)

Theorem spilled_lowering n d :
  0 <= d < 8 ->
  exists ps code spec,
    compile_allocated_checks CMCombined (spilled_source n d) = Pieces ps /\
    force_pieces ps = Some [[code]; []; [EmitModule.end_lines]] /\
    final_module CMCombined (spilled_source n d) = Some (spilled_ir n d) /\
    valid (spilled_ir n d) = Some true /\
    spilled_interface n d = Some spec /\
    safe_entry (spilled_sy n d) (spilled_function n d) spec code /\
    forall w rt hs, well_placed pressure_bounds w -> poll_contract pressure_bounds w rt ->
      exact_attempts d code w rt hs /\
      (forall reason, caller_check w = Some (RTrap reason) -> no_object_attempt code w rt hs) /\
      forall fuel target t trace,
        run_loop fuel rt hs byte_entry code (initial w) = Some (Returned target,t,trace) ->
        byte_agreement n d code w target t trace /\
        byte_source_run (spilled_source n d) (objects w) (byte_argument w) (byte_after n w)
          (Ret (WInt (get_reg S32 RDX t))).
Proof.
  intro Range.
  destruct (spilled_source_safe n d Range)
    as (ps & spec & Build & Emit & Final & Valid & Entry & Safe).
  exists ps,(spilled_code n d),spec.
  split; [exact Build|]. split; [exact Emit|].
  split; [exact Final|]. split; [exact Valid|]. split; [exact Entry|]. split; [exact Safe|].
  intros w rt hs Layout Poll.
  split; [exact (spilled_attempts n d w rt hs Range Layout Poll)|].
  split; [intro why; exact (spilled_denial n d w rt hs why Range Layout Poll)|].
  intros fuel target t trace. exact (spilled_return _ _ _ _ _ _ _ _ _ Range Layout Poll).
Qed.
