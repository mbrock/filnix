(** A call through the linkage table can reach another file in the program.
    We scan both listings and check that the only such call fetches the
    function object for the worker from the file that defines it. *)

From Stdlib Require Import List String ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow Amd64ProcedureLoop Amd64File Amd64Checks Gimso SelectRep SelectRuntime SelectTerms ImageViews SelectCrossEdge FunctionImage SelectImport SelectDriver.
From Backend Require ImageEnvironment EntryServices EntryRuntime SelectRetained.
From Backend Require Import MainFiles MainReplay MainSpace MainTables.
From Backend Require Import SelectFootprint Amd64Aux Amd64Poll.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Lemma services : direct_services files locate V.
Proof. apply EntryServices.exact_check. vm_compute. reflexivity. Qed.
Ltac cases n b Row :=
  change (ImageEnvironment.lower T n = Some b) in Row;
  unfold ImageEnvironment.lower,ImageEnvironment.named in Row;
  cbn [ImageEnvironment.functions T ImageEnvironment.Table ImageEnvironment.inventory filter ImageEnvironment.value ImageEnvironment.key] in Row;
  repeat match type of Row with context [if ?k then _ else _] => destruct k eqn:? end; try discriminate;
  match goal with H : name_eqb n _ = true |- _ => apply term_eqb_eq in H; subst n end; injection Row as <-.
Local Abbreviation WW := (active_world V root).
Lemma kept v m : history v m -> metadata_kept W0 initial v.
Proof.
  intros Hist x X. pose proof (MainTables.meta x X) as R.
  destruct (fixed_bytes _ _ Hist x ltac:(unfold fixed; lia)) as [E M].
  split; [exact E|]. rewrite M. symmetry. exact (proj1 (proj2 (proj2 tables) x X)).
Qed.
Lemma functions D i (Links : EntryRuntime.facts W0 (rt (files i)) initial) :
  forall n x, function_lower (WW D) n = Some x ->
  symbol_address (rt (files i)) (function_object_symbol (name_text n)) = Some (x-16) /\
  forall v m, represents_memory (WW D) v m -> function_header v x.
Proof.
  intros n x Row. destruct (EntryRuntime.functions _ _ _ Links n x Row) as (Symbol & Header & _).
  split; [exact Symbol|]. intros v m Hist.
  exact (SelectRetained.keep_function W0 initial v n x (kept v m Hist) Row Header).
Qed.
