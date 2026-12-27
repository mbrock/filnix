(** We ask the checker to verify tables for a family of
    functions. The compiler chooses one table for a short
    store and another for a store that needs a scratch
    register. It can reuse each table for every literal
    that uses the same instructions. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile Amd64Word
  Amd64Machine Amd64Asm Amd64Step Amd64Procedure Amd64ProcedureLoop Amd64Compiled Amd64AuditState Amd64AuditWorld
  Amd64AuditClaims Amd64AuditDecode Amd64AuditCheck Amd64AuditControl
  Amd64AuditInfer Amd64AuditRun Amd64AuditABI Amd64AuditABIRun Amd64AuditInterface
  Amd64AuditSafety Amd64ByteFamily Amd64AuditAt.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Reusing a table

    The literal determines which instructions the emitter
    needs. We keep the layout and replace the literal by
    a representative of that form when we build the table.
    The checker sees the original instructions. *)

Definition byte_context := mkCtx "read_byte" nm_empty nm_empty 0 0 nm_empty.

Definition representative form :=
  match form with
  | ShortStore _ => ShortStore 0
  | WideStore _ => WideStore 4294967296
  end.

Definition byte_certificate form d :=
  let code := byte_template (representative form) d in
  infer_table 2 code byte_entry starts weaker (abi_transfer byte_bounds code byte_context) common.

Definition byte_check form d :=
  abi_table byte_bounds (byte_template form d) byte_entry byte_context
    (byte_certificate form d).

Definition store_opcode form :=
  match form with
  | ShortStore i => Immediate S64 i (mkAddress RAX 0)
  | WideStore i => Ordinary (IMov S64 (SImm i) RDX)
  end.

Definition check_store form d :=
  let code := byte_template form d in
  check_at code byte_entry starts weaker (abi_transfer byte_bounds code byte_context)
    (byte_certificate form d) 27 (store_opcode form).

(** We compute all rows with the proposed opcode at the
    store. A separate decoding lemma will put the actual
    immediate test back into this check. *)

Lemma store_table form d :
  0 <= d < 8 -> check_store form d = true.
Proof.
  intro Range. destruct form as [i|i]; each_byte d Range; vm_compute; reflexivity.
Qed.

Lemma store_decode form :
  fits_store form = true ->
  exists name suffix args,
    hd_error (store_lines form) = Some (Ins name suffix args) /\
    audit_decode (Ins name suffix args) = Some (store_opcode form).
Proof.
  destruct form as [i|i]; intros Fits.
  - do 3 eexists. split; [reflexivity|].
    change (immediate_fits S64 i = true) in Fits.
    change ((if immediate_fits S64 i then Some (store_opcode (ShortStore i)) else None)
              = Some (store_opcode (ShortStore i))).
    now rewrite Fits.
  - do 3 eexists. split; [reflexivity|].
    change (wide_immediate_fits i = true) in Fits.
    lazy -[wide_immediate_fits]. now rewrite Fits.
Qed.

Lemma store_position form d :
  0 <= d < 8 ->
  nth_error (byte_template form d) 27 = hd_error (store_lines form).
Proof.
  intro Range. destruct form as [i|i]; each_byte d Range; vm_compute; reflexivity.
Qed.

Theorem byte_checked form d :
  fits_store form = true -> 0 <= d < 8 -> byte_check form d = true.
Proof.
  intros Fits Range.
  destruct (store_decode form Fits) as (name & suffix & args & Here & Decode).
  rewrite <- (store_position form d Range) in Here.
  exact (check_at_sound _ _ _ _ _ _ _ _ _ _ _ Here Decode (store_table form d Range)).
Qed.

(** ## What the compiler guarantees

    We discharge the checker premise here. The safety
    theorem needs only the requested byte range and the
    ordinary output of lowering. The caller still supplies
    the stack, object layout and runtime contract specified
    by [safe_entry]. *)

Theorem byte_abi n d :
  0 <= d < 8 -> procedure_abi byte_bounds (byte_template (choose_store n) d) byte_entry.
Proof.
  intro Range. apply (abi_table_sound _ _ _ byte_context (byte_certificate (choose_store n) d)).
  exact (byte_checked _ d (store_fits n) Range).
Qed.

Theorem byte_safe n d code :
  0 <= d < 8 -> byte_lower n d = Some code ->
  exists spec,
    byte_interface n d = Some spec /\
    bounds spec = byte_bounds /\ symbol spec = byte_entry /\
    safe_entry (byte_sy n d) (byte_function n d) spec code.
Proof.
  intros Range Lower. rewrite (byte_emission n d Range) in Lower. injection Lower as <-.
  pose proof (byte_caller n d Range) as Caller.
  destruct (byte_interface n d) as [spec|] eqn:Spec; [|discriminate].
  cbn [option_map] in Caller. injection Caller as Bounds Entry.
  exists spec. split; [reflexivity|]. split; [exact Bounds|]. split; [exact Entry|].
  apply entry_permissions; [exact Spec|]. rewrite Bounds, Entry. exact (byte_abi n d Range).
Qed.
