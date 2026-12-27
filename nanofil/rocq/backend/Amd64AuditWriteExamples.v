(** We compile the bodies of two functions. One clears
    a pointer slot and the other assigns a pointer from
    an argument. Both procedures contain the cold allocator
    and barrier calls that the runtime might need. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Maps Values Memory.
From Backend Require Import Asm Plan PlanTerm Layout Abi Regs Checks Compile
  PizlonateEvidenceProof Amd64Word Amd64Machine Amd64Compiled
  Amd64AuditWorld Amd64AuditState Amd64AuditClaims Amd64AuditControl
  Amd64AuditABI Amd64AuditABIRun Amd64AuditCompiler Amd64AuditInterface
  Amd64AuditSelected Amd64AuditDecode Amd64AuditWriteRun Amd64AuditWritePermission.
From Backend Require PizlonateProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The emitted instructions

    Both bodies write through their first argument.
    We get the symbol and stack size from the compiler
    and check the emitted procedure at that interface. *)

Definition unchecked_write (clear : bool) :=
  let arguments := if clear then [(P,TAtom "p")] else [(P,TAtom "p");(P,TAtom "q")] in
  let src := if clear then Const 0 else Tmp (TAtom "q") in
  PizlonateProof.enc_umodule [UIFunc
    (mkUFunc (TAtom (if clear then "clear" else "put")) (TAtom "export") RVoid arguments
      [mkUBlock (TAtom "start") []
        [UStorePtr src (Tmp (TAtom "p"))] JRetVoid])].

Definition write_code clear :=
  match compile_allocated_checks CMCombined (unchecked_write clear) with
  | Pieces ps =>
      match force_pieces ps with Some ([code] :: _) => code | _ => [] end
  | _ => []
  end.

Definition write_interface clear :=
  match final_module CMCombined (unchecked_write clear) with
  | Some (IFunc f :: _ as md) => function_interface (module_symbols md) f
  | _ => None
  end.

Definition write_entry_name (clear : bool) :=
  if clear then "pizlonatedFIP1065_clear" else "pizlonatedFIP12769_put".

Definition write_bounds (clear : bool) :=
  CallBounds (if clear then 72 else 88) (if clear then [RCX] else [RCX;R9]).

Definition accepted_write clear :=
  match write_interface clear with
  | Some spec => write_audit 2 (bounds spec) (write_code clear) (symbol spec) (context spec)
  | None => false
  end.

Example matched_write_interface clear :
  option_map (fun spec => (symbol spec,bounds spec)) (write_interface clear) =
    Some (write_entry_name clear,write_bounds clear).
Proof. destruct clear; vm_compute; reflexivity. Qed.

Example checked_write clear : accepted_write clear = true.
Proof. destruct clear; vm_compute; reflexivity. Qed.

Definition write_pc (clear : bool) := if clear then 62 else 65.

Example indexed_instruction clear :
  option_map audit_decode (nth_error (write_code clear) (write_pc clear)) =
    Some (Some shadow_store).
Proof. destruct clear; vm_compute; reflexivity. Qed.

(** ## Changing the instruction stream

    An arbitrary index, a missing mask or a saved
    non-pointer register in the lower word would break
    the argument. Each change below affects one emitted
    instruction of the assignment procedure. *)

Definition altered_write pc l :=
  match write_interface false with
  | Some spec =>
      let code := write_code false in
      let altered := firstn pc code ++ l :: skipn (S pc) code in
      write_audit 2 (bounds spec) altered (symbol spec) (context spec)
  | None => false
  end.

Example wrong_index :
  altered_write 65 (ins "mov" "q" [reg "rsi";mem_index 0 "rdx" "rax"]) = false.
Proof. vm_compute. reflexivity. Qed.

Example wrong_mask :
  altered_write 40 (ins "movabs" "q" [imm 1;reg "rsi"]) = false.
Proof. vm_compute. reflexivity. Qed.

Example wrong_source :
  altered_write 63 (ins "mov" "q" [mem (-24) "rbp";reg "rsi"]) = false.
Proof. vm_compute. reflexivity. Qed.

Example wrong_primary_destination :
  altered_write 66 (ins "mov" "q" [reg "r9";mem 8 "rax"]) = false.
Proof. vm_compute. reflexivity. Qed.

Example wrong_marking_symbol :
  altered_write 52 (ins "mov" "q" [gotpcrel "unrelated";reg "rax"]) = false.
Proof. vm_compute. reflexivity. Qed.
