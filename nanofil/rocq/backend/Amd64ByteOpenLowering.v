(** We prove the store and load theorem for a function
    inside a larger module. Its neighbors may include other
    functions, global data and declarations. The compiler
    can discard source items, so we locate the function in
    the final module and use its new index.

    The native machine executes the emitted function in
    isolation. This theorem leaves linking and the behavior
    of the neighboring procedures open. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics Validate.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile Amd64Compiled
  Amd64AuditWorld Amd64AuditCheck Amd64AuditSafety
  Amd64ByteFamily Amd64ByteSource Amd64ByteIRCaller Amd64ByteIRSource
  Amd64ByteAttempt Amd64ByteLowering Amd64LocationEntry
  Amd64ByteOpenReuse Amd64ByteOpenItems Amd64ByteOpenLookup Amd64ByteOpenSource
  Amd64ByteOpenEmit Amd64ByteOpenRun Amd64ByteOpenCall.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition member_behavior n d md code :=
  forall globals runtime w rt hs,
    well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
    let call := named_call (mkGenv md globals runtime) "read_byte" (objects w) (byte_argument w) in
    exact_attempts d code w rt hs /\
    exists m' result, call m' result /\
      (forall m'' other, call m'' other -> m'' = m' /\ other = result) /\
      (byte_ready w -> byte_behavior n d code w rt hs m' result).

Lemma byte_in_context n d md :
  0 <= d < 8 -> valid md = Some true -> In (IFunc (byte_function n d)) md ->
  member_behavior n d md (byte_code n d).
Proof.
  intros Range Valid Member globals runtime w rt hs Layout Poll call.
  split; [exact (compiled_byte_attempts _ _ _ _ _ Range Layout Poll)|].
  pose proof (valid_member_lookup (mkGenv md globals runtime) _ Valid Member) as Lookup.
  assert (Calls : forall m o,
    call m o <-> byte_source_run (byte_source n d) (objects w) (byte_argument w) m o).
  { intros m o. rewrite (byte_source_result _ _ _ _ _ Range Layout).
    exact (open_call_result _ "read_byte" n d w m o Range Layout Lookup). }
  destruct (caller_terminates n d w Range Layout) as (m' & result & Run & _ & Unique).
  pose proof (proj2 (byte_source_run_iff _ _ _ _ _ _ Range) Run) as Source.
  exists m',result. split; [exact (proj2 (Calls _ _) Source)|]. split.
  - intros m'' other. rewrite Calls, (byte_source_run_iff _ _ _ _ _ _ Range). apply Unique.
  - intro Ready. exact (byte_execution _ _ _ _ _ _ _ Range Layout Poll Ready Source).
Qed.

(** The selected computation succeeds even if another
    piece later fails. If the driver obtains the entire
    output, it finds this code at the same index. *)
Theorem byte_lowering_in_module source ps n d :
  0 <= d < 8 -> module_has (byte_item "read_byte" n d) source ->
  compile_allocated_checks CMCombined source = Pieces ps ->
  exists md i piece spec code,
    final_module CMCombined source = Some md /\ valid md = Some true /\
    nth_error md i = Some (IFunc (byte_function n d)) /\
    nth_error ps i = Some piece /\ piece tt = Some [code] /\
    (forall outputs, force_pieces ps = Some outputs -> nth_error outputs i = Some [code]) /\
    Amd64AuditInterface.function_interface (module_symbols md) (byte_function n d) = Some spec /\
    safe_entry (module_symbols md) (byte_function n d) spec code /\
    member_behavior n d md code.
Proof.
  intros Range Has Build.
  destruct (compiled_open_byte _ _ _ _ Range Has Build)
    as (md & i & piece & spec & Final & Valid & Item & Index & Emit & Output &
        Interface & _ & _ & Safe).
  exists md,i,piece,spec,(byte_code n d).
  split; [exact Final|]. split; [exact Valid|]. split; [exact Item|].
  split; [exact Index|]. split; [exact Emit|]. split; [exact Output|].
  split; [exact Interface|]. split; [exact Safe|].
  apply byte_in_context; [exact Range|exact Valid|]. eapply nth_error_In. exact Item.
Qed.
