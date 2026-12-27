(** We prove that the emitted code reads back the
    requested byte even under register pressure. It
    spills the result, does arithmetic on other values
    and reloads the result before the return.

    The checker follows this extra trip through memory
    in the same table as the store and load. It keeps
    the frame accesses out of the object trace. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Memory.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Procedure Amd64AuditWorld
  Amd64AuditDecode Amd64AuditControl Amd64AuditAt
  Amd64Readback Amd64ReadbackCheck Amd64ReadbackRun Amd64ReadbackByte
  Amd64ByteFamily Amd64ByteCertificate Amd64LocationSpills
  Amd64PressureFamily Amd64PressureCertificate.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The second table

    The store literal starts at line 40. We keep the
    same incoming pointer and request one of the eight
    bytes of the word. *)

Definition spilled_query d := Readback RDX d 40.

Definition spilled_phases form d :=
  let layout := spilled_template (representative form) d in
  infer_table 2 layout byte_entry Waiting phase_eqb
    (readback_transfer (spilled_query d) (spilled_certificate form d)) (fun x _ => x).

Lemma spilled_history_ok form d :
  0 <= d < 8 ->
  check_at (spilled_template form d) byte_entry Waiting phase_eqb
    (readback_transfer (spilled_query d) (spilled_certificate form d))
    (spilled_phases form d) 40 (store_opcode form) = true.
Proof.
  intro Range. destruct form as [i|i]; each_byte d Range; vm_compute; reflexivity.
Qed.

Theorem spilled_result_checked n d :
  0 <= d < 8 ->
  check_readback pressure_bounds (spilled_code n d) byte_entry byte_context
    (spilled_query d) (wrap S64 n) (spilled_certificate (choose_store n) d)
    (spilled_phases (choose_store n) d) = true.
Proof.
  intro Range. unfold spilled_code.
  exact (literal_result_checked pressure_bounds (spilled_template (choose_store n) d)
    byte_entry byte_context (spilled_query d) n (spilled_certificate (choose_store n) d)
    (spilled_phases (choose_store n) d) Range (spilled_checked _ d (store_fits n) Range)
    (spilled_literal _ d (store_fits n)) (spilled_history_ok _ d Range)).
Qed.

Theorem spilled_readback n d :
  0 <= d < 8 ->
  readback_spec pressure_bounds (spilled_code n d) byte_entry (spilled_query d) (wrap S64 n).
Proof.
  intro Range. exact (proj2 (readback_sound _ _ _ _ _ _ _ _ (spilled_result_checked n d Range))).
Qed.
