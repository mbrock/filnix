(** The loader publishes the global and leaves room for one allocation.
    A stack write cannot change either object's header. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics Validate Runtime ExternalCalls ExternalMachine.
From Backend Require Import Asm Abi Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow Amd64Checks Amd64Aux
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditInterface Amd64AuditCompiler Amd64AuditWorld Amd64GetterCache
  Gimso SelectRep SelectFootprint SelectRuntime SelectLocalSpace SelectTerms ImageViews.
From Backend Require LockHeap LockReady ViewCold SelectImportedExample SelectGetterExample LocatedMemory.
From Backend Require Import SelectHeap.
From Backend Require LiveLinks.
From Backend Require Import LiveFiles.
Import ListNotations.
Local Open Scope Z_scope.
Definition root := at_file V LiveFiles.root.
Definition md := LiveFiles.source O.
Definition spec : interface.
Proof.
  let value := eval vm_compute in (function_interface (module_symbols md) LiveFiles.Body.main) in
  lazymatch value with Some ?x => exact x end.
Defined.
Lemma bounds n b x : function_lower root n = Some b -> function_bytes root n b x -> 1024 <= x < 98304.
Proof.
  intros E X. change (LiveFiles.lower n = Some b) in E. unfold LiveFiles.lower in E.
  destruct X as [X|[_ X]]; repeat match type of E with context[if ?a then _ else _] => destruct a end;
    try discriminate; injection E as <-; unfold leafbase in X; lia.
Qed.
Lemma metadata_bounds x : metadata root x -> 1024 <= x < 98304.
Proof.
  intros [S|[(o & info & (k & At) & X)|[(n & b & H & B)|(? & BadOpaque & _)]]]; try contradiction.
  - change (2064-16 <= x < 2064) in S. lia.
  - change (In (k,o,info) LiveFiles.origins) in At.
    repeat destruct At as [E|At]; try contradiction; injection E as _ <- <-; lia.
  - exact (bounds _ _ _ H B).
Qed.
Lemma origins : origin_tables root md LiveFiles.s.
Proof.
  split.
  - intros f [E|[]] which Kind; injection E as <-.
    destruct Kind as [<-|[<-|[]]]; eexists; eexists; (split;
      [first [left; reflexivity|right; left; reflexivity]|intros pl Lower; vm_compute in Lower; injection Lower as Eq; subst pl; vm_compute; easy]).
  - split.
    + intros o info (k & At). change (In (k,o,info) LiveFiles.origins) in At.
      repeat destruct At as [E|At]; try contradiction; injection E as _ <- <-; vm_compute; easy.
    + intros x Meta. pose proof (metadata_bounds _ Meta). split.
      * reflexivity.
      * change (~ (98304 <= x < 131400+8 \/ 128 <= x < 128+24 \/ 256 <= x < 768)). lia.
Qed.
Lemma copied n : copies_global md n -> n = PublishedData.key.
Proof.
  intros (f & b & d & [E|[]] & Block & Copy); injection E as <-.
  destruct Block as [<-|[]]. repeat destruct Copy as [E|Copy]; try contradiction; try discriminate. now injection E.
Qed.
Import PublishedData.
Lemma initial_heap : heap memory (fun _ => false) (arrays_of LiveFiles.s) state.
Proof.
  destruct SelectGetterExample.initial_heap. constructor; try assumption.
  - intros b r Found. destruct (SelectGetterExample.only_object _ _ Found) as [-> ->]. split; reflexivity.
  - intros b r Found x [NZ _]. destruct (SelectGetterExample.only_object _ _ Found) as [-> ->]. contradiction NZ. reflexivity.
  - intros b r Found a _. destruct (SelectGetterExample.only_object _ _ Found) as [-> ->]. reflexivity.
Qed.
Lemma entry : ready root md LiveFiles.first.
Proof.
  constructor.
  - apply ready_admitted. split; [|split; [constructor|]].
    2: { intros g i [E|[]] Found; injection E as <-.
         change (Some spec = Some i) in Found. injection Found as <-. vm_compute. easy. }
    split; [now left|]. exists spec,(Amd64AuditWorld.World LiveFiles.s memory (fun _ => false) (fun _ => CNone)).
    split; [vm_compute; reflexivity|]. do 3 (split; [reflexivity|]).
    split; [|split; [reflexivity|split; [intros i Member; contradiction|exact I]]].
    split.
    + constructor; [vm_compute; easy|reflexivity|vm_compute; easy|vm_compute; easy|left; vm_compute; easy|intros r Bad; contradiction].
    + split; [|split; [vm_compute; easy|split; [vm_compute; easy|split; [left; vm_compute; easy|reflexivity]]]].
      exists (plain (fun _ => True)). split.
      { intros t Map Change. apply heap_on_all. apply (heap_outside _ _ _ _ _ initial_heap Map).
        intros x Inside. assert (R : 48 <= x < 80).
        { destruct (Z_lt_ge_dec x 48), (Z_lt_ge_dec x 80); try lia; exfalso; apply Inside;
          intros b r F; destruct (SelectGetterExample.only_object _ _ F) as [-> ->].
          all: split; [change (x < 48 \/ 80 <= x); lia|intros [N _]; apply N; reflexivity]. }
        rewrite (proj1 (Change x ltac:(change (~ (98304 <= x < 131400 \/ 144 <= x < 152 \/ 256 <= x < 768)); lia))).
        change (image x = bytes state x). unfold image. destruct (Z.ltb_spec x 128); [reflexivity|lia]. }
      split.
      { intros x Range b r _ F. destruct (SelectGetterExample.only_object _ _ F) as [-> ->].
        change (98304 <= x < 131408 \/ 128 <= x < 152 \/ 256 <= x < 768) in Range.
        split; [right; change (80 <= x); lia|intros [Bad _]; apply Bad; reflexivity]. }
      split.
      { apply no_frames; [reflexivity|]. split; [intros k i Bad; contradiction|]. split; [intros k i Bad; contradiction|].
        intros b r _ F. destruct (SelectGetterExample.only_object _ _ F) as [-> ->].
        refine (registered root _ _ _ _ key (Cache 16 64) false eq_refl _). repeat split. }
      split; [intros n; exact I|]. split.
      * intros n g flag E. destruct (published_entry _ _ _ E) as [-> [-> ->]]. repeat split. exists obj. easy.
      * split; [exact origins|]. split.
        { split; [intros lw b flag|split; [intros lw n|split; [intros lw n|split; [intros k i Bad|intros x (k & i & Bad & _)]; contradiction]]];
            intros (d & r & a & _ & F & _ & NZ & _);
            destruct (SelectGetterExample.only_object _ _ F) as [-> ->]; exfalso; apply NZ; reflexivity. }
        split; [|apply empty_registration]. intros x X b r _ F. destruct (SelectGetterExample.only_object _ _ F) as [-> ->].
        split; [change (x < 48 \/ 80 <= x)|split; [intros [Bad _]|intros a q (o & _ & _ & Bad & _)]; exfalso; apply Bad; reflexivity].
        clear F. destruct X as [R|M|Frame|n g flag E R|g Bad|u b r a lw C D F P NZ].
        -- change (98304 <= x < 131408 \/ 128 <= x < 152 \/ 256 <= x < 768) in R. lia.
        -- pose proof (metadata_bounds x M). lia.
        -- destruct Frame as (p & o & Path & _). induction Path; [contradiction H; reflexivity|assumption].
        -- destruct (published_entry _ _ _ E) as (_ & -> & _). change (16 <= x < 32) in R. lia.
        -- contradiction.
        -- destruct (SelectGetterExample.only_object _ _ F) as [-> ->]. contradiction NZ. reflexivity.
  - split; [|intros; now split]. split; [left; now split|]. split; [reflexivity|].
    intros x X. change (image x = mark 0 x). unfold image. destruct (Z.ltb_spec x 128); [|lia].
    change ((if (x =? 16) || (x =? 24) then 64 else if x =? 130 then 2 else if x =? 8 then 64 else
      if x <? 128 then arena_byte x else sample_byte x) = mark 0 x).
    unfold arena_byte,mark. repeat match goal with |- context[?a =? ?b] => destruct (Z.eqb_spec a b) | |- context[?a <? ?b] => destruct (Z.ltb_spec a b) end; easy || lia.
  - intros n b x H X. pose proof (bounds _ _ _ H X).
    change (~ (98304 <= x < 131408 \/ 128 <= x < 152 \/ 256 <= x < 768)). lia.
  - intros x. change (0 <= 0 < 256). lia.
  - split; intros b r F; destruct (SelectGetterExample.only_object _ _ F) as [-> ->]; vm_compute; easy.
  - reflexivity.
  - split; [intros n lk a items l flags [Bad|[]]; discriminate|exact (proj2 (proj1 published_hit))].
  - intros n [Copy (_ & g & Found)]. rewrite (copied _ Copy) in Found. discriminate.
  - intros n g sig [[Copy _] [Find _]]. rewrite (copied _ Copy) in Find. discriminate.
  - intros n [(f & b & d & args & [E|[]] & Block & Call) _]; injection E as <-.
    destruct Block as [<-|[]]. repeat destruct Call as [E|Call]; try contradiction; try discriminate;
      injection E as <- <- <-; (split; [reflexivity|eexists; reflexivity]).
  - intros n [Copy _]. rewrite (copied _ Copy). left. exists (Cache 16 64),false,obj. repeat split.
  - intros v t m [Region Keep] Change. split; [|reflexivity].
    assert (Same : forall x, fixed x \/ 96 <= x < 128 -> bytes t x = bytes v x /\ mapped t x = mapped v x).
    { intros x R. apply Change. change (~ (98304 <= x < 131400 \/ 128+16 <= x < 128+24 \/ 256 <= x < 768)). unfold fixed in R. lia. }
    split; [|intros x X; rewrite (proj1 (Same x (or_introl X))),(proj2 (Same x (or_introl X))); now apply Keep].
    destruct Region as (Rows & Map & Mark). unfold phase. rewrite (proj1 (Same 96 ltac:(right;lia))). split; [exact Rows|].
    split; intros x X; [rewrite (proj2 (Same x (or_intror X))); auto|rewrite (proj1 (Same x ltac:(right;lia))); auto].
  - intros v t m K ro arr b r a z value H _ _ Found _ Lo Hi Map Write.
    pose proof (LiveLinks.range _ _ _ _ H Found). destruct H as [Region Keep].
    split; [|reflexivity]. split.
    + eapply LiveLinks.phase_move; [exact Region|reflexivity| |exact Map]. intros x X. rewrite Write. apply write_bytes_outside; lia.
    + intros x Fix. rewrite Write,Map. unfold write_at. rewrite write_bytes_outside by (unfold fixed in Fix; lia). now apply Keep.
  - intros v t m K ro arr b r a p lw H Heap Auth B Found _ _ NZ. contradiction (NZ (LiveLinks.plain _ _ _ _ _ H Heap b r B Found)).
  - apply flat_locals; [reflexivity|]. intros g [E|[]]. injection E as <-. reflexivity.
  - apply sample_inline; reflexivity.
  - apply empty_confined.
Qed.
