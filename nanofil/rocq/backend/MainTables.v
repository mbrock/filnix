(** The linked caller supplies an anonymous origin. The other four
    origins describe the two compiled functions in the image. *)
From Stdlib Require Import List String ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Abi Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Procedure Amd64AuditInterface Amd64AuditCompiler SelectRep SelectRuntime SelectTerms ImageViews ImageEnvironment.
From Backend Require SelectContext.
From Backend Require Import MainFiles MainReplay MainCells MainSpace.
Import ListNotations.
Local Open Scope Z_scope.

Lemma pin n x : function_lower W0 n = Some x -> x = 17760 \/ x = 33568 \/ x = 4096.
Proof.
  change (function_lower W0 n) with (ImageEnvironment.lower T n).
  unfold ImageEnvironment.lower,named. cbn [functions T Table inventory filter value key].
  repeat match goal with |- context[if ?t then _ else _] => destruct t end;
    intro E; try discriminate; injection E as <-; first [left;reflexivity|right;left;reflexivity|right;right;reflexivity].
Qed.
Lemma meta x : metadata W0 x -> 1024 <= x < 12272 \/ 12432 <= x < 98304.
Proof.
  intros [S|[(o & info & (k & At) & X)|[(n & b & H & B)|(? & BadOpaque & _)]]]; try contradiction.
  - change (2064-16 <= x < 2064) in S. lia.
  - change (In (k,o,info) origins) in At.
    repeat destruct At as [E|At]; try contradiction; injection E as _ <- <-; lia.
  - pose proof (pin _ _ H). unfold function_bytes in B. lia.
Qed.
Lemma tables : origin_tables W0 (source O) initial.
Proof.
  split.
  - intros f [E|[]] which Kind. injection E as <-. destruct Kind as [<-|[<-|[]]];
      eexists; eexists; split; [right;left;reflexivity| |do 2 right;left;reflexivity|];
      intros pl Lower; vm_compute in Lower; injection Lower as Eq; subst pl; vm_compute; easy.
  - split.
    + intros o info (k & At). change (In (k,o,info) origins) in At.
      repeat destruct At as [E|At]; try contradiction; injection E as _ <- <-; vm_compute; easy.
    + intros x M. pose proof (meta _ M). split.
      * change ((x <? 2^47-16) = true). apply Z.ltb_lt. lia.
      * change (~ (98304 <= x < 132424+8 \/ 128 <= x < 128+24 \/ 256 <= x < 768)). lia.
Qed.
Lemma no_copy n : ~ Gimso.copies_global (source O) n.
Proof.
  intros (f & bl & d & [E|[]] & Block & Copy). injection E as <-.
  destruct Block as [<-|[<-|[]]]; repeat destruct Copy as [E|Copy]; try contradiction; discriminate.
Qed.
Lemma link : SelectContext.static_link W0 (source O) initial (limit initial).
Proof.
  constructor.
  - intros n [C _]. contradiction (no_copy n C).
  - intros n lk a items linkage flags [E|[]]. discriminate.
  - exact (proj1 tables).
  - exact (proj1 (proj2 tables)).
  - intros f spec [E|[]] Found. injection E as <-. vm_compute in Found. injection Found as <-. vm_compute. easy.
Qed.
