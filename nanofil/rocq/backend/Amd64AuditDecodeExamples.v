(** We decode the complete bodies of several functions that
    nanofil emits. This checks both sides of each branch,
    including the blocks that call the access reporter.
    We also try malformed operands and a partly mapped word. *)

From Stdlib Require Import List String ZArith Bool.
From Backend Require Import Asm Layout Checks Compile Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Flow Amd64Compiled Amd64CompiledExamples
  Amd64Procedure Amd64ProcedureExamples Amd64ProcedureLoop Amd64ProcedureLoopCount
  Amd64ProcedureExtended Amd64StaticUsesExamples Amd64AuditDecode Amd64AuditDecodeProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## From the entry label to the size directive

    The scan skips local labels. It accepts [ud2] only
    immediately after a call to the reporter, which stops
    the procedure. The last such pair must be followed by
    the size directive for this function. *)

Local Fixpoint decoded_body (entry : string) (code : list line) :=
  match code with
  | Label (LSym _) :: rest => decoded_body entry rest
  | (Ins _ _ _ as l) :: rest =>
      match audit_decode l with
      | Some Fail =>
          match rest with
          | Ins "ud2" None [] :: more =>
              match more with
              | Dir (DSize (LSym name)) :: _ => String.eqb name entry
              | _ => decoded_body entry more
              end
          | _ => false
          end
      | Some Trap => false
      | Some _ => decoded_body entry rest
      | None => false
      end
  | _ => false
  end.

Local Definition decoded_piece source index entry :=
  match compile_allocated_checks CMCombined source with
  | Pieces ps =>
      match force_pieces ps with
      | Some outputs =>
          match nth_error outputs index with
          | Some [code] =>
              match label_pc code entry with
              | Some pc => decoded_body entry (skipn pc code)
              | None => false
              end
          | _ => false
          end
      | None => false
      end
  | _ => false
  end.

Example decoded_countdown : decoded_piece unchecked_repeat 0 repeat_entry = true.
Proof. vm_compute. reflexivity. Qed.

Example decoded_read_back : decoded_piece unchecked_reads 0 read_back_entry = true.
Proof. vm_compute. reflexivity. Qed.

Example decoded_stores : decoded_piece unchecked_stores 0 "pizlonatedFIP1066_clear" = true.
Proof. vm_compute. reflexivity. Qed.

Example decoded_extended :
  decoded_piece unchecked_extended 0 (extended_entry false) = true /\
  decoded_piece unchecked_extended 1 "pizlonatedFIP1066_set_extended" = true /\
  decoded_piece unchecked_extended 2 (extended_entry true) = true.
Proof. vm_compute. repeat split. Qed.

(** ## Rejected lines and missing bytes

    The base must be a full address register. A store of
    an immediate to a 64-bit destination takes a signed
    32-bit immediate. Even a well-formed memory operation
    can still encounter an unmapped byte. *)

Example rejected_operands :
  map audit_decode
    [ins "fld" "t" [mem 0 "eax"];
     ins "fstp" "t" [mem 2147483648 "rax"];
     ins "mov" "q" [reg "ecx";mem 0 "rax"];
     ins "mov" "q" [imm 2147483648;mem 0 "rax"];
     ins "mov" "q" [mem 0 "rdi";mem 0 "rax"];
     ins "test" "b" [imm 256;mem 0 "rax"];
     ins0 "jae" [plt "unknown"];
     ins0 "ud2" [reg "rax"]] = repeat None 8.
Proof. vm_compute. reflexivity. Qed.

(** A returning reporter can reach the instruction after the
    call. The procedure runner gives that trap no next state. *)
Example decoded_trap rt h s :
  audit_decode (ins0 "ud2" []) = Some Trap /\
  procedure_step rt h (ins0 "ud2" []) s = None.
Proof. split; reflexivity. Qed.

Example decoded_exchange :
  audit_decode (ins "lock cmpxchg" "q" [reg "rcx";mem (-8) "rdx"]) =
    Some (Exchange S64 RCX (mkAddress RDX (-8))).
Proof. vm_compute. reflexivity. Qed.

(** The shadow read can use the same register as both
    index and destination. The stack pointer cannot serve
    as an index, even for an address calculation. *)
Example decoded_indices :
  let operand i := OMemIndex (LInt 0) "rdx" i in
  audit_decode (ins "mov" "q" [operand "rsi";reg "rsi"]) =
    Some (IndexedLoad (mkAddress RDX 0) RSI RSI) /\
  audit_decode (ins "lea" "q" [operand "rsi";reg "rax"]) =
    Some (IndexedLea (mkAddress RDX 0) RSI RAX) /\
  audit_decode (ins "mov" "q" [operand "esi";reg "rsi"]) = None /\
  audit_decode (ins "lea" "q" [operand "rsp";reg "rax"]) = None.
Proof. vm_compute. repeat split. Qed.

(** A pointer store can consult the collector's marking flag
    and write a word to the shadow array. We require the
    register widths and the immediate used by these lines. *)
Example decoded_shadow_store :
  let operand i := OMemIndex (LInt 0) "rdx" i in
  let marking := "filc_current_marking_state" in
  audit_decode (ins "mov" "q" [gotpcrel marking;reg "rax"]) = Some (Rip marking RAX) /\
  audit_decode (ins "cmp" "l" [imm 0;mem 0 "rax"]) = Some (CompareZero (mkAddress RAX 0)) /\
  audit_decode (ins "mov" "q" [reg "rsi";operand "r8"]) =
    Some (IndexedStore (mkAddress RDX 0) R8 RSI) /\
  audit_decode (ins "mov" "q" [reg "rsi";operand "rsp"]) = None /\
  audit_decode (ins "mov" "q" [reg "esi";operand "r8"]) = None /\
  audit_decode (ins "mov" "l" [reg "esi";operand "r8"]) = None /\
  audit_decode (ins "cmp" "l" [imm 1;mem 0 "rax"]) = None.
Proof. vm_compute. repeat split. Qed.

Local Definition nine_bytes :=
  mkMachine (fun _ => 8192) (fun _ => false) (write_at S64 zero_bytes 8192 37)
    (fun p => (8192 <=? p) && (p <? 8201)).

Example decoded_faults rt h :
  match procedure_step rt h (ins "mov" "q" [mem 0 "rax";reg "rdx"]) nine_bytes with
  | Some (Continue None,t) => get_reg S64 RDX t = 37
  | _ => False
  end /\
  procedure_step rt h (ins "mov" "q" [mem 2 "rax";reg "rdx"]) nine_bytes = None /\
  procedure_step rt h (ins "fld" "t" [mem 0 "rax"]) nine_bytes = None /\
  procedure_step rt h (ins "fstp" "t" [mem 0 "rax"]) (set_x87 [37] nine_bytes) = None.
Proof.
  do 4 match goal with
    | |- context [procedure_step rt h ?l ?s] =>
        let decoded := eval vm_compute in (audit_decode l) in
        lazymatch decoded with Some ?op => rewrite (audit_decode_sound rt h l op s eq_refl) end
    end.
  vm_compute. repeat split.
Qed.
