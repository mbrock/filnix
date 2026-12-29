(** A pointer needs two registers. What happens if the named arguments
    leave only one register free, or none? These examples check that
    the function can read the rest of the pointer from the stack. *)

From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Values Semantics Ops IRNotation.
From Backend Require Import Asm Plan Layout Regs Amd64Compiled Amd64AuditCompiler SelectRep SelectDriver SelectHomes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition three := ir_fn{ "local" "three"(L %"x", L %"y", L %"z") -> (RClass P) {
  @"entry": %"cursor" : P = VaArgs #24 => ret %"cursor"
} }.
Definition four := ir_fn{ "local" "four"(L %"x", L %"y", L %"z", L %"t") -> (RClass P) {
  @"entry": %"cursor" : P = VaArgs #32 => ret %"cursor"
} }.

From Backend Require SelectBodyEntry.
Definition installed f := match items [IFunc f] with
  | x :: _ => match final_image f (lowered x) (context x), body_image f (lowered x) (context x) with
    | None, Some _ => SelectBodyEntry.body_ok f (lowered x) (context x) | _,_ => false end
  | _ => false end.

Example split_pair : inputs (private_body three) =
    [LocReg "d"; LocReg "c"; LocReg "r8"; LocReg "r9"; LocStack 0] /\ installed three = true.
Proof. vm_compute. now split. Qed.
Example stack_pair : inputs (private_body four) =
    [LocReg "d"; LocReg "c"; LocReg "r8"; LocReg "r9"; LocStack 0; LocStack 1] /\ installed four = true.
Proof. vm_compute. now split. Qed.
