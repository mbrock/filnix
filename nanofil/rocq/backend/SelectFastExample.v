(** A caller can use the public address of a local function even
    when a direct call would skip its public entry. The caller narrows
    each argument to the width it specifies at the call. The last
    example shows why this shortcut stops at four argument words. *)

From Stdlib Require Import List Bool String ZArith.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics IRNotation.
From Backend Require Import Asm Layout Regs Amd64Survives LocatedAllocation Gimso SelectDriver SelectFamilies.
Import ListNotations.
Local Open Scope string_scope.

Definition with_input k := [IFunc ir_fn{ "export" "outer"(k %"x") -> (RClass W) {
  @"entry": %"p" : P = Copy $"inner"; %"q" : F = CheckFunction %"p";
    rawcall %"y" : W = %"q"(W %"x") => ret %"y"
} }; IFunc ir_fn{ "local" "inner"(W %"x") -> (RClass W) {
  @"entry": => ret %"x"
} }].

Definition program := with_input W.

Example public_call : validated program /\ existsb (fam_fast program) (items program) = true /\ covered family program.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split.
  - intros f [E|[E|[]]]; injection E as <-; reflexivity.
  - split; [|vm_compute; reflexivity]. intros f pl rc bs b i [E|[E|[]]]; injection E as <-;
      intros _ _ _ [<-|[]] InI; repeat destruct InI as [<-|InI]; try contradiction; exact I.
Qed.

(** The caller receives a value with a nonzero high half. After block
    entry, the copy, the check and the call, the callee sees seven. *)
Example narrowed_input m :
  let md := with_input L in
  let n := TAtom "inner" in
  let ge := mkGenv md [(n,mkPtr 4096 (Fn n))] (fun _ _ => None) in
  validated md /\ existsb (fam_fast md) (items md) = true /\
  match md with
  | [IFunc f; IFunc g] => exists fr d,
      call_frame f [WInt 4294967303] = Some fr /\
      Nat.iter 4 (fun r => match r with Next c => step ge c | _ => r end)
        (Next (mkConfig fr [] m (-1))) = Next d /\
      c_frame d = mkFrame g [(TAtom "x",WInt 7)] [] None (Enter (TAtom "entry") None)
  | _ => False end.
Proof. intros. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  eexists. eexists. split; [reflexivity|]. split; reflexivity.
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
