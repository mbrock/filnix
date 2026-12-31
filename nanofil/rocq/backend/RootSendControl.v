(** A variadic caller returns the integer that it gets from a library.
    The last pointer crosses the register boundary, so the [[thunk]]
    must recover its lower word from the stack. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Semantics IRNotation.
From Backend Require Import Asm Plan Layout Regs SelectDriver Amd64Compiled Amd64AuditCompiler
  SelectRep Gimso Amd64Survives SelectInvoke SelectImportLane SelectResult Amd64Flow
  SelectImportPacket SelectOutsideForm SelectNamedSpan Amd64ProcedureLoop.
From Backend Require SelectLibrarySpan SelectNamedSend SelectFamilies SelectMemoryALU PacketRoot.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Definition relay := ir_fn{ "export" "relay"(P %"list", L %"x", P %"y") -> (RClass W) {
  @"entry": %"cursor" : P = VaArgs #24;
    call %"z" : W = $"consume"(P %"list", L %"x", P %"y") => ret %"z"
} }.
Definition file := [IFunc relay].
Definition os := match force_pieces (module_code_allocated file) with Some l => l | None => [] end.
Definition sends := flat_map (fun x => match action x with
  | Instruction _ _ _ op => match decode_named (SelectFamilies.unmark op) with
    | Some (_,General d,TEntry n (SigNumber sig),args) => [(x,d,n,sig,args)]
    | _ => [] end | _ => [] end) (items file).

(** The thunk clears the integer's lower word and copies the last
    pointer's lower word before it calls the generic entry. *)
Example packet : validated file /\ variadic_func relay = true /\ PacketRoot.drop relay = 32%Z /\
  match sends with
  | [(x,d,n,sig,args)] =>
    let code := output_lines os in
    start os x = 38%nat /\ import_pop args = 16%Z /\ import_room args = true /\
    SelectFamilies.fam_outside file x = true /\ result_type (context x) d = RClass W /\
    label_pc code (prefix_name n sig ++ ".generic")%string = Some 239%nat /\
    nth_error code 245 = Some (ins "mov" "q" [imm 0; mem 392 "rbx"]) /\
    nth_error code 249 = Some (ins "mov" "q" [reg "rax"; mem 400 "rbx"]) /\
    nth_error code 253 = Some (ins "call" "q" [ind (mem 8 "rsi")]) /\
    SelectLibrarySpan.capable (SigNumber sig) (binding_of (context x) (General d)) args = true /\
    SelectLibrarySpan.check os file n sig args (context x) (General d) = true
  | _ => False end.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** The first word holds the fast entry. A caller that just filled
    the thread buffer must call through the second word instead. *)
Example wrong_slot :
  let swap := fun line => if SelectMemoryALU.same_lines [line] [ins "call" "q" [ind (mem 8 "rsi")]]
    then ins "call" "q" [ind (mem 0 "rsi")] else line in
  match sends with
  | [(x,d,n,sig,args)] =>
    SelectLibrarySpan.check (map (map (map swap)) os) file n sig args (context x) (General d) = false
  | _ => False end.
Proof. vm_compute. reflexivity. Qed.
