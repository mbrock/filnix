(** The reference compiler checks every store. The
    scheduler can check a larger interval at one store
    and let a later store reuse the result. Both paths
    give the emitter a sequence of full checks.

    We keep the sizes of the first two checks and
    record a choice at each subsequent store. A store
    can request a new check or use an earlier proof for
    its own address. The input need not make the same
    choice at every store. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile
  PizlonateEvidenceProof Amd64Compiled Amd64Patch Amd64Overlay Amd64OverlayPipeline
  Amd64TwinWords Amd64TwinFinal.
From Backend Require PizlonateProof.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Inductive check_note :=
| AtStore
| BeforeUse
| FromEarlier (source : name).

Definition write_test (note : check_note) n to :=
  let q := twin_name to in
  let p := operand to in
  match note with
  | AtStore => Let q A (Check 0 n Write 1) [p]
  | BeforeUse => Let q A (CheckAhead 0 n Write 1 8) [p]
  | FromEarlier src => Let q A (Renew 0 n Write 1) [Tmp src;p]
  end.

Record write_action := Action { fresh : bool; write : write_to }.

Fixpoint later_writes i steps :=
  match steps with
  | [] => []
  | Action again w :: tail =>
      let rest := later_writes (i+1) tail in
      if again then store_check i (whole w) :: store_use i (whole w) :: rest
      else twin_store w :: rest
  end.

Definition write_insts x d y n m a b steps :=
  write_test a n Base :: twin_store (Base,x) :: flight d ::
  write_test b m Derived :: twin_store (Derived,y) ::
  later_writes 2 steps.

Definition write_function x d y n m a b steps :=
  ir_fn{ "export" "patch"(P %"p") -> RVoid {
    @"entry": code (write_insts x d y n m a b steps) => ret void
  } }.

Definition write_module x d y n m a b steps :=
  [IFunc (write_function x d y n m a b steps)].

Definition full_writes md :=
  exists x d y n m a b steps,
    -2147483648 <= d <= 2147483647 /\
    8 <= n <= 2147483647 /\ 8 <= m <= 2147483647 /\
    md = write_module x d y n m a b steps.

Lemma writes_again i ws :
  later_writes i (map (Action true) ws) = inserted i (map whole ws).
Proof.
  revert i. induction ws as [|w ws IH]; intro i; [reflexivity|].
  cbn [map later_writes inserted]. now rewrite IH.
Qed.

Lemma writes_reused i ws :
  later_writes i (map (Action false) ws) = map twin_store ws.
Proof.
  revert i. induction ws as [|w ws IH]; intro i; [reflexivity|].
  cbn [map later_writes]. now rewrite IH.
Qed.

Theorem write_reference x d y ws :
  optimized_stores CMReference x d (twin_changes y ws) =
    write_module x d y 8 8 AtStore AtStore (map (Action true) ws).
Proof.
  unfold write_module, write_function, write_insts. rewrite writes_again. reflexivity.
Qed.

Definition mixed_writes :=
  [Action false (Base,3); Action true (Derived,4);
   Action true (Base,5); Action false (Derived,6)].

Example different_choices :
  valid (write_module 1 4 2 8 8 AtStore AtStore mixed_writes) = Some true /\
  valid (write_module 1 4 2 7 8 AtStore AtStore mixed_writes) <> Some true.
Proof. vm_compute. split; [reflexivity|discriminate]. Qed.
