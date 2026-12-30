(** This caller sends printf a format pointer and nine doubles. The
    [[thunk]] copies eight doubles from registers and one from the stack.
    We change the manifest without changing the caller or its code. *)
From Stdlib Require Import List ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax.
From Backend Require Import Amd64File Amd64Flow SelectLibraryExample Gimso.
From Backend Require SelectCrossEdge ImageViews LibrarySafety LibraryMixed SelectDriverExample.
Import ListNotations.
Local Open Scope Z_scope.

Definition single : Fin.t 1 := Fin.F1.
Definition reader (_ : Fin.t 1) := SelectCrossEdge.File double_caller double_code
  (runtime double_code double_helper) double_link double_ge (fun _ => None).
Definition locate x := option_map (fun p => (single,p)) (line_at double_link x).
Definition check owners name sig fixed := LibrarySafety.checked reader (fun _ => O) (@ImageViews.constant 1 w) owners
  locate (fun _ => symbol_address (runtime double_code double_helper))
  (fun _ n => if term_eqb n name then Some (LibraryMixed.Spec sig 999 999 (RClass W) fixed) else None)
  (fun _ _ => true).

Example accepted : validated double_caller /\ compiles_to_amd64 double_caller double_code /\
  check [] (fn_name printf_fn) 0 [P] = true.
Proof. split; [vm_compute; reflexivity|]. split; [exists (SelectDriverExample.build double_caller)|]; vm_compute; repeat split. Qed.

Example rejected : let n := fn_name printf_fn in
  check [] (fn_name print_fn) 0 [P] = false /\ check [] n 135 [P] = false /\
  check [(n,single)] n 0 [P] = false /\ check [] n 0 [W] = false.
Proof. vm_compute. repeat split. Qed.
