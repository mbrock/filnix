(** We run the two tests of ResultFused.v on small modules. Each example shows
    a module that passes next to one that fails, so neither test gives the same
    answer to every module. *)
From Stdlib Require Import String List ZArith Bool.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Plan Abi Regs Amd64Compiled SetjmpExitLoop ResultRow ResultRun ResultCheck ResultCheckRun ResultFused.
From Backend Require SelectDriver.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The modules

    In both modules [gives] returns a pointer and a long in a result area. The
    caller reads them in the first module and ignores them in the second. *)
Definition gives_two := IFunc (gives (RTuple [P;L]) (JRets [Tmp (TAtom "a");Const 7])).
Definition reads_two := [IFunc (asks (CTuple [(TAtom "x",P);(TAtom "n",L)]) "gives");gives_two].
Definition ignores_two := [IFunc (asks CVoid "gives");gives_two].
Definition given {A} (x : option A) := match x with Some _ => true | None => false end.

(** ## Testing while emitting

    The compiler emits code for both modules. The fused emission refuses only
    the second. *)
Example emission_splits :
  (given (force_pieces (module_code_allocated reads_two)),given (force_pieces (agreeing_code reads_two))) = (true,true) /\
  (given (force_pieces (module_code_allocated ignores_two)),given (force_pieces (agreeing_code ignores_two))) = (true,false).
Proof. split; vm_compute; reflexivity. Qed.
(** It also covers a module in which the callee calls [setjmp]. *)
Example emission_covers_setjmp : given (force_pieces (agreeing_code pair)) = true.
Proof. vm_compute. reflexivity. Qed.

(** ## Testing the checker's items

    The checker has items for both modules, and the test separates them. It has
    no items for [both_held], so the test fails on a module that the check of
    ResultCheck.v passes. *)
Example items_split :
  (forallb present (SelectDriver.pieces reads_two),parts_fit reads_two (SelectDriver.pieces reads_two)) = (true,true) /\
  (forallb present (SelectDriver.pieces ignores_two),parts_fit ignores_two (SelectDriver.pieces ignores_two)) = (true,false).
Proof. split; vm_compute; reflexivity. Qed.
Example items_miss_setjmp : results_agree pair = true /\ parts_fit pair (SelectDriver.pieces pair) = false.
Proof. split; vm_compute; reflexivity. Qed.
