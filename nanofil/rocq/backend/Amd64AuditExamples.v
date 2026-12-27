(** These examples check the entire procedure, from its entry
    through its return or failure. We give the checker the
    size of the stack area and the registers that hold
    [[lower]] words. The other input registers can
    contain any words. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile Amd64Word
  Amd64Memory Amd64Machine Amd64Step Amd64Flow Amd64Procedure Amd64LoopAttempt
  Amd64Compiled Amd64CompiledExamples Amd64HalfReachExamples Amd64ProcedureExamples
  Amd64ProcedureLoopCount Amd64ProcedureLoopIR Amd64NativeLoopEntry
  Amd64RawAuthorityExamples Amd64ReuseAgreement Amd64NativeReuseExample
  Amd64StaticUsesExamples Amd64ProcedureExtended
  Amd64AuditState Amd64AuditWorld Amd64AuditClaims Amd64AuditEffect Amd64AuditDecode
  Amd64AuditCheck Amd64AuditControl Amd64AuditRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## One capability

    The caller passes a pointer's address in [%rdx] and
    its lower bound in [%rcx]. The checker tracks the lower
    bound across spills, a loop and repeated accesses. *)

Definition one_root := CallBounds 72 [RCX].
Definition two_roots := CallBounds 88 [RCX;R9].

Definition clear_code :=
  match force_pieces (module_code_allocated repeated_stores) with
  | Some ([code] :: _) => code
  | _ => []
  end.

Definition clear_entry := "pizlonatedFIP1066_clear".

Definition named_context name := mkCtx name nm_empty nm_empty 0 0 nm_empty.

Example audit_count :
  audit 2 one_root repeat_code repeat_entry count_context = true.
Proof. vm_compute. reflexivity. Qed.

Example audit_reads :
  audit 2 one_root read_back_code read_back_entry (rc_cx read_context) = true.
Proof. vm_compute. reflexivity. Qed.

Example audit_clear :
  audit 2 one_root clear_code clear_entry (named_context "clear") = true.
Proof. vm_compute. reflexivity. Qed.

Example audit_byte :
  audit 2 one_root emitted_byte_code byte_entry byte_context = true.
Proof. vm_compute. reflexivity. Qed.

(** ## Extended precision

    The constant uses the red zone for a temporary word.
    A copy uses a second pointer whose lower bound arrives
    in [%r9]. *)

Definition set_code :=
  match compile_allocated_checks CMCombined unchecked_extended with
  | Pieces ps =>
      match force_pieces ps with
      | Some (_ :: [code] :: _) => code
      | _ => []
      end
  | _ => []
  end.

Definition set_entry := "pizlonatedFIP1066_set_extended".

Example audit_set :
  audit 2 one_root set_code set_entry (named_context "set_extended") = true.
Proof. vm_compute. reflexivity. Qed.

Example audit_copy :
  audit 2 two_roots (extended_code false) (extended_entry false)
    (named_context "copy_extended") = true.
Proof. vm_compute. reflexivity. Qed.

Example audit_reuse :
  audit 2 two_roots (extended_code true) (extended_entry true)
    (named_context "reuse_extended") = true.
Proof. vm_compute. reflexivity. Qed.

(** ## What makes the checker say no?

    The replacements below all decode. We change a word source,
    a destination and a comparison while preserving instruction
    positions. We also try both sides of the last legal byte of
    a range that the optimizer reused. *)

Definition at_line (code : list line) pc l :=
  firstn pc code ++ l :: skipn (S pc) code.

Definition count_mutation pc l :=
  audit_decode l <> None /\
  audit 2 one_root (at_line repeat_code pc l) repeat_entry count_context = false.

Example cannot_use_address_as_root :
  nth_error repeat_code 20 = Some (ins "mov" "q" [reg "rcx";mem (-48) "rbp"]) /\
  count_mutation 20 (ins "mov" "q" [reg "rdx";mem (-48) "rbp"]).
Proof. vm_compute. repeat split; discriminate. Qed.

Example cannot_overwrite_return_or_header :
  nth_error repeat_code 37 = Some (ins "mov" "q" [reg "rbx";mem 0 "rax"]) /\
  count_mutation 37 (ins "mov" "q" [reg "rbx";mem 8 "rbp"]) /\
  count_mutation 37 (ins "mov" "q" [reg "rbx";mem (-8) "rcx"]).
Proof. vm_compute. repeat split; discriminate. Qed.

Example cannot_omit_readonly_bit :
  nth_error repeat_code 35 = Some (ins "test" "b" [imm 6;mem (-2) "rcx"]) /\
  count_mutation 35 (ins "test" "b" [imm 4;mem (-2) "rcx"]).
Proof. vm_compute. repeat split; discriminate. Qed.

Example cannot_omit_lower_branch :
  let changed := at_line read_back_code 29 (ins "mov" "q" [reg "rax";reg "rax"]) in
  audit 2 one_root changed read_back_entry (rc_cx read_context) = false.
Proof. vm_compute. reflexivity. Qed.

Definition displaced_byte d :=
  at_line emitted_byte_code 30 (ins "lea" "q" [mem d "r10";reg "rax"]).

Example reuses_only_inside :
  emitted_byte_code = displaced_byte 3 /\
  audit 2 one_root (displaced_byte 7) byte_entry byte_context = true /\
  audit 2 one_root (displaced_byte 8) byte_entry byte_context = false /\
  audit 2 one_root (displaced_byte (-1)) byte_entry byte_context = false.
Proof. vm_compute. repeat split. Qed.

Example needs_both_roots :
  audit 2 (CallBounds 88 [RCX]) (extended_code true) (extended_entry true)
    (named_context "reuse_extended") = false.
Proof. vm_compute. reflexivity. Qed.
