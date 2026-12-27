(** We change the assembly of the byte load and run
    both checkers on the result. A different byte can
    still lie in the same word. A second load can also
    stay in bounds and leave the return value unchanged.

    We keep the calling convention, the expected store
    and the requested byte fixed. We can change the
    physical registers and still pass both checks. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Memory.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Procedure Amd64ProcedureLoop Amd64AuditWorld Amd64AuditState Amd64AuditClaims
  Amd64AuditDecode Amd64AuditAt Amd64AuditControl Amd64AuditCheck Amd64AuditRun Amd64AuditABI Amd64AuditABIRun
  Amd64AuditExamples Amd64ByteFamily Amd64ByteCertificate Amd64ByteSource Amd64LocationByte
  Amd64Readback Amd64ReadbackCheck Amd64ReadbackRun Amd64ReadbackByte.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Checking changed assembly

    We infer both tables again for each candidate.
    The first result covers safety and the calling
    convention. The second includes the requested
    store, load and return. *)

Definition byte_verdict code n d :=
  let table := infer_table 2 code byte_entry starts weaker
    (abi_transfer byte_bounds code byte_context) common in
  let phases := infer_table 2 code byte_entry Waiting phase_eqb
    (readback_transfer (byte_query d) table) (fun x _ => x) in
  (abi_table byte_bounds code byte_entry byte_context table,
   check_readback byte_bounds code byte_entry byte_context
     (byte_query d) (wrap S64 n) table phases).

Definition example_word := 305419896.
Definition example_code := byte_code example_word 3.

Example offset_three :
  byte_verdict example_code example_word 3 = (true,true).
Proof. vm_compute. reflexivity. Qed.

Definition actual_byte d :=
  at_line example_code 30 (ins "lea" "q" [mem d "r10";reg "rax"]).

Example offset_seven :
  byte_verdict (actual_byte 7) example_word 3 = (true,false) /\
  byte_verdict (actual_byte 7) example_word 7 = (true,true).
Proof. vm_compute. now split. Qed.

Example outside_offsets :
  byte_verdict (actual_byte 8) example_word 3 = (false,false) /\
  byte_verdict (actual_byte (-1)) example_word 3 = (false,false).
Proof. vm_compute. now split. Qed.

(** Changing only the low byte leaves the requested
    byte intact. The checker still detects the changed
    word that the procedure would leave in memory. *)
Example wrong_literal :
  byte_verdict (at_line example_code 27 (ins "mov" "q" [imm 305419897;mem 0 "rax"]))
    example_word 3 = (true,false).
Proof. vm_compute. reflexivity. Qed.

Example wrong_result_register :
  byte_verdict (at_line example_code 32 (ins "mov" "l" [reg "eax";reg "edx"]))
    example_word 3 = (true,false).
Proof. vm_compute. reflexivity. Qed.

Definition discarded_byte :=
  at_line example_code 29 (ins "movzb" "l" [mem 3 "r10";reg "r11d"]).

Example extra_load :
  byte_verdict discarded_byte example_word 3 = (true,false).
Proof. vm_compute. reflexivity. Qed.

(** ## Changing the allocation

    We exchange the roles of the allocator's two
    caller-saved registers. The incoming address now
    lives in R11 and the displaced pointer in R10.
    We move the lower word to another slot and copy
    the displaced address into the load operand. *)

Definition reallocated_code form d :=
  let pc := byte_reuse_pc form in
  let code := byte_template form d in
  let code := at_line code 11 (ins "mov" "q" [reg "rdx";reg "r11"]) in
  let code := at_line code 12 (ins "mov" "q" [reg "rcx";mem (-24) "rbp"]) in
  let code := at_line code 14 (ins "mov" "q" [reg "r11";reg "rax"]) in
  let code := at_line code 15 (ins "mov" "q" [mem (-24) "rbp";reg "rcx"]) in
  let code := at_line code (pred pc) (ins "lea" "q" [mem d "r11";reg "r10"]) in
  let code := at_line code pc (ins "mov" "q" [reg "r10";reg "rax"]) in
  let code := at_line code (S pc) (ins "movzb" "l" [mem 0 "rax";reg "r11d"]) in
  at_line code (S (S pc)) (ins "mov" "l" [reg "r11d";reg "edx"]).

Example reallocated_short :
  byte_verdict (reallocated_code (choose_store example_word) 3) example_word 3 = (true,true).
Proof. vm_compute. reflexivity. Qed.

Example reallocated_wide :
  byte_verdict (reallocated_code (choose_store 81985529216486895) 7) 81985529216486895 7 =
    (true,true).
Proof. vm_compute. reflexivity. Qed.

(** ## All literals and byte offsets

    The reallocation leaves the literal at line 27.
    We check the other lines and use the original
    decode proof for the literal itself. *)

Definition alternate_table form d :=
  let code := reallocated_code (representative form) d in
  infer_table 2 code byte_entry starts weaker (abi_transfer byte_bounds code byte_context) common.

Definition alternate_phases form d :=
  let code := reallocated_code (representative form) d in
  infer_table 2 code byte_entry Waiting phase_eqb
    (readback_transfer (byte_query d) (alternate_table form d)) (fun x _ => x).

Lemma alternate_rows form d :
  let code := reallocated_code form d in
  let table := alternate_table form d in
  0 <= d < 8 ->
  nth_error code 27 = nth_error (byte_template form d) 27 /\
  check_at code byte_entry starts weaker (abi_transfer byte_bounds code byte_context)
    table 27 (store_opcode form) = true /\
  check_at code byte_entry Waiting phase_eqb (readback_transfer (byte_query d) table)
    (alternate_phases form d) 27 (store_opcode form) = true.
Proof.
  intros code table Range. subst code table.
  destruct form as [i|i]; each_byte d Range; vm_compute; now repeat split.
Qed.

Theorem alternate_checked n d :
  let form := choose_store n in
  0 <= d < 8 ->
  check_readback byte_bounds (reallocated_code form d) byte_entry byte_context
    (byte_query d) (wrap S64 n) (alternate_table form d) (alternate_phases form d) = true.
Proof.
  intros form Range.
  destruct (alternate_rows form d Range) as (Same & Safety & History).
  destruct (byte_literal_at form d (store_fits n) Range)
    as (name & suffix & args & Here & Decode).
  rewrite <- Same in Here.
  assert (Safe : abi_table byte_bounds (reallocated_code form d) byte_entry byte_context
    (alternate_table form d) = true).
  { exact (check_at_sound _ _ _ _ _ _ _ _ _ _ _ Here Decode Safety). }
  refine (literal_result_checked byte_bounds (reallocated_code form d) byte_entry byte_context
    (byte_query d) n (alternate_table form d) (alternate_phases form d) Range Safe _ History).
  exists name,suffix,args. exact (conj Here Decode).
Qed.
