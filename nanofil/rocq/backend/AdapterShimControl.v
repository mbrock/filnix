(** With one named pointer the private label follows the body label.
    With two pointers the machine first reloads two argument words
    from the stack. Both adapters must call the original body label. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax IRNotation.
From Backend Require Import Asm Plan Layout Amd64Compiled Amd64AuditCompiler Amd64ProcedureLoop SelectDriver.
From Backend Require Regs Joint.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.

Definition one := ir_fn{ "local" "write"(P %"p") -> RVoid {
  @"start": %"args" : P = VaArgs #8 => ret void
} }.
Definition two := ir_fn{ "local" "write"(P %"p", P %"q") -> RVoid {
  @"start": %"args" : P = VaArgs #8 => ret void
} }.

(** Moving just the body label by one line leaves the adapter and all
    the later instruction positions intact. The checker must still
    refuse the displaced target. *)
Definition probe f := let md := [IFunc f] in
  match force_pieces (Regs.module_code_allocated md),items md with
  | Some os,x::y::z::_ =>
    let ls := output_lines os in
    let dest := impl_symbol (pl_sig (lowered x)) (name_text (fn_name f)) in
    match ls with
    | a::b::c::d::e::rest =>
      let shifted := a::b::c::e::d::rest in
      Some (start os x,start os y,start os z,List.length (shim f (lowered x) (context x)),
        cuts os md (start os y),label_pc ls dest,label_pc shifted dest,
        Joint.adapter_listing md ls os x,Joint.adapter_listing md shifted os x)
    | _ => None end
  | _,_ => None end.

Example label_only : probe one = Some (4,5,16,1,true,Some 4,Some 5,true,false).
Proof. vm_compute. reflexivity. Qed.
Example stack_moves : probe two = Some (4,7,20,3,true,Some 4,Some 5,true,false).
Proof. vm_compute. reflexivity. Qed.
