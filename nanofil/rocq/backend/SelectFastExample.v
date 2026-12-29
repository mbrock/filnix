(** A caller can use the public address of a local function even
    when a direct call would skip its public entry. The second example
    shows why this shortcut stops at four argument words. *)

From Stdlib Require Import List Bool String ZArith.
From Nanofil Require Import Term Syntax IRNotation.
From Backend Require Import Asm Layout Regs Amd64Survives LocatedAllocation Gimso SelectDriver SelectFamilies.
Import ListNotations.
Local Open Scope string_scope.

Definition program := [IFunc ir_fn{ "export" "outer"(W %"x") -> (RClass W) {
  @"entry": %"p" : P = Copy $"inner"; %"q" : F = CheckFunction %"p";
    rawcall %"y" : W = %"q"(W %"x") => ret %"y"
} }; IFunc ir_fn{ "local" "inner"(W %"x") -> (RClass W) {
  @"entry": => ret %"x"
} }].

Example public_call : validated program /\ existsb (fam_fast program) (items program) = true /\ covered family program.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split.
  - intros f [E|[E|[]]]; injection E as <-; reflexivity.
  - split; [|vm_compute; reflexivity]. intros f pl rc bs b i [E|[E|[]]]; injection E as <-;
      intros _ _ _ [<-|[]] InI; repeat destruct InI as [<-|InI]; try contradiction; exact I.
Qed.

(** The third pointer occupies two stack words. The shim moves them
    into registers, so a nested arrival cannot treat it as a label. *)
Example stack_moves_required :
  let file := [IFunc ir_fn{ "local" "third"(P %"a", P %"b", P %"c") -> (RClass P) {
    @"entry": => ret %"c"
  } }] in
  match items file with
  | x :: _ => action x = Entry /\ has_private_entry (entry_plan (fn x) (lowered x)) = true /\
      shim (fn x) (lowered x) (context x) <> [label (private_label (cx_name (rc_cx (context x))))]
  | [] => False end.
Proof. vm_compute. split; [reflexivity|]. split; [reflexivity|discriminate]. Qed.
