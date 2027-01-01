(** Changing only the linkage of the callee changes the label the caller
    needs. We give each caller a file with the other entry to check that
    the presence of a strong label alone does not suffice. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax IRNotation.
From Backend Require Import Asm Layout Regs SelectDriver SelectFamilies ScalarInventory.
Import ListNotations.
Local Open Scope string_scope.

Definition caller := ir_fn{ "export" "outer"(W %"x") -> (RClass W) {
  @"start": call %"y":W = $"f"(W %"x") => ret %"y" } }.
Definition local := ir_fn{ "local" "f"(W %"x") -> (RClass W) { @"start": => ret %"x" } }.
Definition public := ir_fn{ "export" "f"(W %"x") -> (RClass W) { @"start": => ret %"x" } }.

Definition calls f := let md := [IFunc caller; IFunc f] in filter (fam_call_for true md) (items md).
Definition decisions f name other :=
  let body := ins0 "ret" [] in
  map (fun x => (target x, binding [label name; body] x, binding [label other; body] x,
    binding [Dir (DWeak (LSym name)); label name; body] x, binding [label name] x)) (calls f).

Example private_entry : decisions local ".Lf..direct" "pizlonatedFIP135_f" =
  [(Some ".Lf..direct",true,false,false,false)].
Proof. vm_compute. reflexivity. Qed.

Example public_entry : decisions public "pizlonatedFIP135_f" ".Lf..direct" =
  [(Some "pizlonatedFIP135_f",true,false,false,false)].
Proof. vm_compute. reflexivity. Qed.
