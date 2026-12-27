(** We run the sequence checker on the compiler output
    for a function that stores a word and reads one of its
    bytes. A single range test covers both accesses. The
    address calculation for the byte and the load occupy
    two lines in the assembly and one row in the proof. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile Amd64Word
  Amd64Memory Amd64Machine Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64Compiled Amd64RawAuthorityExamples Amd64ReuseAgreement Amd64NativeReuseExample
  Amd64AuditWorld Amd64AuditClaims Amd64AuditLines Amd64AuditRun Amd64AuditExamples
  Amd64SequencePath Amd64SequenceTable Amd64SequenceByte Amd64SequenceCheck.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The compiler output

    The instruction at line 30 adds three to the original
    address. Line 31 reads a single byte. We check the
    entire procedure, including the guard and its failure
    branches, with the same caller interface as before. *)

Definition check_byte code d mark :=
  audit_byte_sequence 2 one_root code byte_entry byte_context 30 d mark.

Example emitted_pair : check_byte emitted_byte_code 3 None = true.
Proof. vm_compute. reflexivity. Qed.

Example one_row_for_two_lines :
  let table := byte_table 2 one_root emitted_byte_code byte_entry byte_context 30 3 None in
  vacant table 30 = false /\ vacant table 31 = true /\ vacant table 32 = false.
Proof. vm_compute. now split. Qed.

Theorem emitted_sequence_safe : procedure_safe one_root emitted_byte_code byte_entry.
Proof. exact (audit_byte_sequence_safe _ _ _ _ _ _ _ _ emitted_pair). Qed.

Example displacement_checked :
  check_byte (displaced_byte 7) 7 None = true /\
  check_byte (displaced_byte 7) 3 None = false /\
  check_byte (displaced_byte 8) 8 None = false /\
  check_byte (displaced_byte (-1)) (-1) None = false.
Proof. vm_compute. repeat split. Qed.

Example changed_destination :
  check_byte (at_line emitted_byte_code 31
    (ins "movzb" "l" [mem 0 "rax";reg "r11d"])) 3 None = false.
Proof. vm_compute. reflexivity. Qed.

(** ## An incoming edge to the load

    We insert a label just before the load, then try
    adding a branch back to it. The original checker can
    justify the repeated read because [%rax] still holds
    a checked address. The sequence checker refuses to
    treat the pair as one step with this extra entry. *)

Definition interior_name := ".Lread_byte.again".
Definition with_label := firstn 31 emitted_byte_code ++
  label interior_name :: skipn 31 emitted_byte_code.
Definition with_back_edge := at_line with_label 33 (ins0 "jz" [sym interior_name]).

Example label_allowed : check_byte with_label 3 (Some interior_name) = true.
Proof. vm_compute. reflexivity. Qed.

Example back_edge_refused :
  instructions_at with_back_edge 30 (byte_body 3 (Some interior_name)) = true /\
  label_pc with_back_edge interior_name = Some 32 /\
  audit 2 one_root with_back_edge byte_entry byte_context = true /\
  check_byte with_back_edge 3 (Some interior_name) = false.
Proof. vm_compute. repeat split. Qed.

(** ## From unchecked instructions to a machine result

    The compiler starts with an unchecked word store and
    a byte load in a different block. We identify the
    accepted procedure in its output and run it with the
    caller that observes the byte value eighteen. *)

Theorem compiled_sequence hs :
  exists ps outputs code,
    compile_allocated_checks CMCombined unchecked_byte = Pieces ps /\
    force_pieces ps = Some outputs /\ nth_error outputs O = Some [code] /\
    final_module CMCombined unchecked_byte = Some byte_module /\
    Validate.valid byte_module = Some true /\
    check_byte code 3 None = true /\ procedure_safe one_root code byte_entry /\
    byte_executes hs code.
Proof.
  destruct byte_piece as (ps & outputs & pl & code & Build & All & At & Final &
    Valid & Lower & Emit).
  exists ps,outputs,code. split; [exact Build|]. split; [exact All|].
  split; [exact At|]. split; [exact Final|]. split; [exact Valid|].
  rewrite (Amd64RawAuthorityExamples.concrete_piece pl code Lower Emit).
  exact (conj emitted_pair (conj emitted_sequence_safe (byte_returns hs))).
Qed.
