(** A variadic caller passes four pointers to an exported function.
    The last pointer occupies two stack slots. The caller then asks
    another file for a pointer and returns it to the adapter. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics IRNotation.
From Backend Require Import Asm Plan Layout Regs SelectDriver Amd64Compiled Amd64AuditCompiler
  SelectRep Gimso Amd64Survives SelectDirectSend SelectCall SelectInvoke SelectImportLane
  SelectResult Amd64Flow SelectImportPacket SelectReservation SelectHomes.
From Backend Require SelectFamilies SelectWire PacketRoot SelectPacket.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Definition parent := ir_fn{ "export" "adapter"(P %"a", P %"b", P %"c", P %"d") -> (RClass P) {
  @"entry": %"cursor" : P = VaArgs #32;
    call void $"child"(P %"a", P %"b", P %"c", P %"d");
    call %"out" : P = $"other"(P %"a", P %"b", P %"c", P %"d") => ret %"out"
} }.
Definition child := ir_fn{ "export" "child"(P %"a", P %"b", P %"c", P %"d") -> RVoid {
  @"entry": => ret void
} }.
Definition file := [IFunc parent; IFunc child].
Definition os := match force_pieces (module_code_allocated file) with Some l => l | None => [] end.
From Backend Require Import SelectNamedSpan SelectOutsideForm Amd64ProcedureLoop.

Definition sends := flat_map (fun x => match action x with
  | Instruction _ _ _ op => match decode_named (SelectFamilies.unmark op) with
    | Some (_,General channel,t,args) => [(x,channel,t,args)]
    | _ => [] end | _ => [] end) (items file).

Example exported_entry : validated file /\ variadic_func parent = true /\ PacketRoot.drop parent = 48%Z /\
  SelectWire.direct_mode file child = false /\
  lookup (TAtom "d") (SelectWire.direct_args file child) = Some (SelectRep.Pointer (LocStack 2) (LocStack 3)) /\
  match sends with
  | [(x,Plain None,TImplementation n sig,args);_] =>
    let target := impl_symbol sig (name_text n) in
    let lines := direct_send (context x) false (Abi.fast_args args) target in
    SelectFamilies.fam_call_for false file x = true /\ private_callee (context x) n = false /\
    label_pc (output_lines os) target = Some 243%nat /\ cuts os file 243 = true /\
    start os x = 44%nat /\ resumes os file x = [60%nat] /\ List.length lines = 16%nat /\
    emitted x = lines ++ release 32 ++ rfast_result (context x) Registers (channels_of (General (Plain None)))
  | _ => False end.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example pointer_return : match sends with
  | [_;(x,d,TEntry n (SigNumber sig),args)] => let rc := context x in
    let tail := release (import_pop args) ++ rfast_result rc Registers (channels_of (General d)) in
    result_type rc d = RClass P /\ import_pop args = 32%Z /\
    import_room args = true /\ skipn 16 (emitted x) = tail /\
    span os file (start os x + 16) tail = true /\ cuts os file (start os x + 16 + List.length tail) = true /\
    match Abi.adapter_return (result_type rc d) with
    | Some res => spans os file n sig args rc d res = true
    | None => False end
  | _ => False end.
Proof. vm_compute. repeat split; reflexivity. Qed.
