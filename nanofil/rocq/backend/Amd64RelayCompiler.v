(** We start from an unchecked loop that reads
    one word, adds a displacement to the pointer
    and writes the word back through the sum.
    The input may repeat the store to either
    address any number of times. The theorem
    covers the modes that combine check reuse
    and [[half_check|half checks]]. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile
  PizlonateEvidenceProof Amd64Compiled Amd64BufferModule
  Amd64AuditInterface Amd64AuditSafety Amd64ByteFamily
  Amd64Patch Amd64Overlay Amd64EmitSafety Amd64EmitChoice Amd64EmitTrial
  Amd64TwinWords Amd64Relay Amd64RelayValid Amd64RelayFinal Amd64RelayFuse
  Amd64RelayLayout Amd64RelayCode Amd64RelayCertificate.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Theorem ordinary_relay_lowering mode d ws :
  narrows mode -> -2147483648 <= d <= 2147483647 ->
  certified_compilation certify_relay mode (relay_source d ws).
Proof.
  intros Mode Fits.
  destruct (final_relay mode d ws Mode Fits) as (Final & Valid & Compile).
  pose proof (relay_output d ws Fits Valid) as Out.
  set (targets := map (relay_at d) ws).
  set (inline := relay_inline d targets).
  split; [apply relay_valid|].
  exists (relay_program d targets), (relay_interface inline),
    (relay_listing inline d (relay_side d) targets).
  split; [exact Final|]. split; [exact Valid|]. split; [exact Compile|].
  split; [exact (validated_guards _ _ Valid (proj1 Out))|exact Out].
Qed.

Corollary ordinary_relay_checked mode d ws :
  narrows mode -> -2147483648 <= d <= 2147483647 ->
  check_compilation certify_relay mode (relay_source d ws) = Some true.
Proof.
  intros Mode Fits. apply certified_trial. now apply ordinary_relay_lowering.
Qed.

(** The conclusion identifies the output, including
    the frame layout and the selected guard. Its
    safety claim covers attempted accesses even
    when a load or store cannot complete. *)
Corollary ordinary_relay_safe mode d ws :
  narrows mode -> -2147483648 <= d <= 2147483647 ->
  let src := relay_source d ws in
  let md := relay_final d ws in
  let f := relay_program d (map (relay_at d) ws) in
  let targets := map (relay_at d) ws in
  let inline := relay_inline d targets in
  let code := relay_listing inline d (relay_side d) targets in
  let it := relay_interface inline in
  final_module mode src = Some md /\
  compile_allocated_checks mode src = Pieces (module_code_allocated md) /\
  force_pieces (module_code_allocated md) = Some (single_output code) /\
  function_interface (module_symbols md) f = Some it /\
  safe_entry (module_symbols md) f it code.
Proof.
  intros Mode Fits.
  destruct (final_relay mode d ws Mode Fits) as (Final & Valid & Compile).
  destruct (relay_output d ws Fits Valid) as (Output & Spec & Safe & _).
  exact (conj Final (conj Compile (conj Output (conj Spec Safe)))).
Qed.
