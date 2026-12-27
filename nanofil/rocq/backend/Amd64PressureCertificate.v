(** We prove memory safety for the emitted function
    with both pointer words on the stack. The incoming
    pointer uses the same argument registers as in
    the smaller function. The caller must allow for
    a larger stack frame.

    We reuse the two store forms and their decoding
    proofs. We generate the safety table with the
    new instruction positions and frame size. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile
  Amd64Machine Amd64Asm Amd64Step Amd64Compiled Amd64AuditState Amd64AuditWorld
  Amd64AuditClaims Amd64AuditDecode Amd64AuditCheck Amd64AuditControl
  Amd64AuditInfer Amd64AuditRun Amd64AuditABI Amd64AuditABIRun Amd64AuditInterface
  Amd64AuditSafety Amd64AuditAt Amd64ByteFamily Amd64ByteCertificate
  Amd64LocationSpills Amd64PressureFamily.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The literal at line 40

    The ABI table uses a representative of the short
    or wide store. At the one instruction that differs
    we put back the exact decoded operand. *)

Definition spilled_certificate form d :=
  let code := spilled_template (representative form) d in
  infer_table 2 code byte_entry starts weaker
    (abi_transfer pressure_bounds code byte_context) common.

Lemma spilled_position form d :
  nth_error (spilled_template form d) 40 = hd_error (store_lines form).
Proof. destruct form; vm_compute; reflexivity. Qed.

Lemma spilled_literal form d :
  fits_store form = true ->
  exists name suffix args,
    nth_error (spilled_template form d) 40 = Some (Ins name suffix args) /\
    audit_decode (Ins name suffix args) = Some (store_opcode form).
Proof. intro Fit. rewrite spilled_position. exact (store_decode _ Fit). Qed.

Lemma spilled_rows_ok form d :
  0 <= d < 8 ->
  check_at (spilled_template form d) byte_entry starts weaker
    (abi_transfer pressure_bounds (spilled_template form d) byte_context)
    (spilled_certificate form d) 40 (store_opcode form) = true.
Proof.
  intro Range. destruct form as [i|i]; each_byte d Range; vm_compute; reflexivity.
Qed.


Lemma literal_rows_checked a code entry cx table pc form :
  fits_store form = true ->
  nth_error code pc = hd_error (store_lines form) ->
  check_at code entry starts weaker (abi_transfer a code cx) table pc (store_opcode form) = true ->
  abi_table a code entry cx table = true.
Proof.
  intros Fits Position Rows.
  destruct (store_decode _ Fits) as (name & suffix & args & Here & Decode).
  rewrite <- Position in Here.
  exact (check_at_sound _ _ _ _ _ _ _ _ _ _ _ Here Decode Rows).
Qed.

Theorem spilled_checked form d :
  fits_store form = true -> 0 <= d < 8 ->
  abi_table pressure_bounds (spilled_template form d) byte_entry byte_context
    (spilled_certificate form d) = true.
Proof.
  intros Fits Range.
  exact (literal_rows_checked pressure_bounds (spilled_template form d) byte_entry byte_context
    (spilled_certificate form d) 40 form Fits (spilled_position form d) (spilled_rows_ok form d Range)).
Qed.

Theorem spilled_abi n d :
  0 <= d < 8 -> procedure_abi pressure_bounds (spilled_code n d) byte_entry.
Proof.
  intro Range. unfold spilled_code. apply (abi_table_sound _ _ _ byte_context (spilled_certificate (choose_store n) d)).
  exact (spilled_checked _ d (store_fits n) Range).
Qed.

(** ## The compiler result

    The procedure theorem applies to each attempted
    instruction, including an access that faults.
    We recover the argument supplying its permission
    from the compiler's own calling convention. *)

Lemma safe_interface sy f a entry code :
  option_map (fun spec => (bounds spec, symbol spec)) (function_interface sy f) = Some (a,entry) ->
  procedure_abi a code entry ->
  exists spec, function_interface sy f = Some spec /\
    bounds spec = a /\ symbol spec = entry /\ safe_entry sy f spec code.
Proof.
  destruct (function_interface sy f) as [spec|] eqn:Spec; [|discriminate].
  cbn [option_map]. intro Caller. injection Caller as <- <-. intro Checked.
  exists spec. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  exact (entry_permissions _ _ _ _ Spec Checked).
Qed.

Theorem spilled_safe n d code :
  0 <= d < 8 -> spilled_lower n d = Some code ->
  exists spec,
    spilled_interface n d = Some spec /\
    bounds spec = pressure_bounds /\ symbol spec = byte_entry /\
    safe_entry (spilled_sy n d) (spilled_function n d) spec code.
Proof.
  intros Range Lower. rewrite (spilled_emission n d Range) in Lower.
  assert (Unique : forall x y : list line, Some x = Some y -> x = y) by congruence.
  apply Unique in Lower. subst code.
  exact (safe_interface _ _ _ _ _ (spilled_caller n d Range) (spilled_abi n d Range)).
Qed.

Theorem spilled_source_safe n d :
  0 <= d < 8 ->
  exists ps spec,
    compile_allocated_checks CMCombined (spilled_source n d) = Pieces ps /\
    force_pieces ps = Some [[spilled_code n d]; []; [EmitModule.end_lines]] /\
    final_module CMCombined (spilled_source n d) = Some (spilled_ir n d) /\
    valid (spilled_ir n d) = Some true /\
    spilled_interface n d = Some spec /\
    safe_entry (spilled_sy n d) (spilled_function n d) spec (spilled_code n d).
Proof.
  intro Range.
  destruct (spilled_safe n d _ Range (spilled_emission n d Range))
    as (spec & Spec & _ & _ & Safe).
  exists (module_code_allocated (spilled_ir n d)),spec.
  split; [exact (spilled_pieces n d Range)|].
  split; [exact (spilled_module_emission n d Range)|].
  split; [exact (spilled_final n d Range)|].
  split; [exact (spilled_valid n d Range)|]. exact (conj Spec Safe).
Qed.
