(** A call through the linkage table can reach another file in the program.
    We scan both listings and check that the only such call fetches the
    function object for the worker from the file that defines it. *)

From Stdlib Require Import List String ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow Amd64ProcedureLoop Amd64File Amd64Checks Gimso SelectRep SelectRuntime SelectTerms ImageViews SelectCrossEdge FunctionImage SelectImport SelectDriver.
From Backend Require ImageEnvironment EntryServices.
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
Lemma functions D i : forall n x, function_lower (WW D) n = Some x ->
  symbol_address (rt (files i)) (function_object_symbol (name_text n)) = Some (x-16) /\
  forall v m, represents_memory (WW D) v m -> function_header v x.
Proof.
  intros n x Row. split; [cases n x Row; reflexivity|]. intros v m Hist.
  pose proof (MainTables.pin n x Row) as R.
  destruct (word v m (x-16) Hist ltac:(unfold fixed; intros; lia)) as [M E],(word v m (x-8) Hist ltac:(unfold fixed; intros; lia)) as [N F].
  unfold function_header. unfold word_at in E,F. rewrite E,F,M,N. destruct R as [->|[->| ->]]; vm_compute; easy.
Qed.
