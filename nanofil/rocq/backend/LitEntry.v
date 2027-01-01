(** The loader publishes the global and keeps a separate private literal.
    A stack write cannot change either object. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics Validate Runtime ExternalCalls ExternalMachine.
From Backend Require Import Asm Abi Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow Amd64Checks Amd64Aux
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditInterface Amd64AuditCompiler Amd64AuditWorld Amd64GetterCache
  Gimso SelectRep SelectFootprint SelectRuntime SelectLocalSpace SelectTerms ImageViews.
From Backend Require LockHeap LockReady ViewCold SelectImportedExample SelectGetterExample LocatedMemory.
From Backend Require Import SelectHeap.
From Backend Require LitLinks.
From Backend Require Import LitFiles.
Import ListNotations.
Local Open Scope Z_scope.
Definition root := at_file V LitFiles.root.
Definition md := LitFiles.source O.
Definition spec : interface.
Proof.
  let value := eval vm_compute in (function_interface (module_symbols md) LitFiles.Body.main) in
  lazymatch value with Some ?x => exact x end.
Defined.
Lemma bounds n b x : function_lower root n = Some b -> function_bytes root n b x -> 1024 <= x < 98304.
Proof.
  intros E X. change (LitFiles.lower n = Some b) in E. unfold LitFiles.lower in E.
  destruct X as [X|[_ X]]; repeat match type of E with context[if ?a then _ else _] => destruct a end;
    try discriminate; injection E as <-; unfold leafbase in X; lia.
Qed.
Lemma metadata_bounds x : metadata root x -> 1024 <= x < 98304.
Proof.
  intros [S|[(o & info & (k & At) & X)|[(n & b & H & B)|(b & Bad & _)]]].
  - change (2064-16 <= x < 2064) in S. lia.
  - change (In (k,o,info) LitFiles.origins) in At.
    repeat destruct At as [E|At]; try contradiction; injection E as _ <- <-; lia.
  - exact (bounds _ _ _ H B).
  - contradiction.
Qed.
Lemma origins : origin_tables root md LitFiles.s.
Proof.
  split.
  - intros f [E|[]] which Kind; injection E as <-.
    destruct Kind as [<-|[<-|[]]]; eexists; eexists; (split;
      [first [left; reflexivity|right; left; reflexivity]|intros pl Lower; vm_compute in Lower; injection Lower as Eq; subst pl; vm_compute; easy]).
  - split.
    + intros o info (k & At). change (In (k,o,info) LitFiles.origins) in At.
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
Lemma initial_heap : heap memory (fun _ => false) (arrays_of LitFiles.s) state.
Proof.
  destruct SelectGetterExample.initial_heap. constructor; try assumption.
  - intros b r Found. destruct (SelectGetterExample.only_object _ _ Found) as [-> ->]. split; reflexivity.
  - intros b r Found x [NZ _]. destruct (SelectGetterExample.only_object _ _ Found) as [-> ->]. contradiction NZ. reflexivity.
  - intros b r Found a _. destruct (SelectGetterExample.only_object _ _ Found) as [-> ->]. reflexivity.
Qed.
Lemma initial_history : history LitFiles.s initial.
Proof.
  split.
  - split; [now split|]. split; [reflexivity|].
    intros x X. change (image x = mark 128 x). unfold image.
    destruct (Z.ltb_spec x 96), (Z.ltb_spec x 128); try lia; reflexivity.
  - split; [intros; now split|]. intros x X. split; [|now split].
    change (image x = (if x <? 112 then 0 else mark 128 x)). unfold image. destruct (Z.ltb_spec x 96), (Z.ltb_spec x 128), (Z.ltb_spec x 112); try lia; reflexivity.
Qed.
Lemma entry : ready root md LitFiles.first.
Proof.
  constructor.
  - apply ready_admitted. split; [|split; [constructor|]].
    2: { intros g i [E|[]] Found; injection E as <-.
         change (Some spec = Some i) in Found. injection Found as <-. vm_compute. easy. }
    split; [now left|]. exists spec,(Amd64AuditWorld.World LitFiles.s initial (fun _ => false) (fun _ => CNone)).
    split; [vm_compute; reflexivity|]. do 3 (split; [reflexivity|]).
    split; [|split; [reflexivity|split; [intros i Member; contradiction|exact I]]].
    split.
    + constructor; [vm_compute; easy|reflexivity|vm_compute; easy|vm_compute; easy|left; vm_compute; easy|intros r Bad; contradiction].
    + split; [|split; [vm_compute; easy|split; [vm_compute; easy|split; [left; vm_compute; easy|reflexivity]]]].
      exists (SelectFootprint.plain (fun b => b = global_id 64)). split.
      { intros t Map Change. assert (Heap : heap memory (fun _ => false) (arrays_of LitFiles.s) t).
        { apply (heap_outside _ _ _ _ _ initial_heap Map).
        intros x Inside. assert (R : 48 <= x < 80).
        { destruct (Z_lt_ge_dec x 48), (Z_lt_ge_dec x 80); try lia; exfalso; apply Inside;
          intros b r F; destruct (SelectGetterExample.only_object _ _ F) as [-> ->].
          all: split; [change (x < 48 \/ 80 <= x); lia|intros [N _]; apply N; reflexivity]. }
        rewrite (proj1 (Change x ltac:(change (~ (98304 <= x < 131400 \/ 144 <= x < 152 \/ 256 <= x < 768)); lia))).
        change (image x = bytes state x). unfold image. destruct (Z.ltb_spec x 96); [reflexivity|lia]. }
        apply heap_on_all in Heap. constructor.
        2: { intros b r d o -> -> _ _ N. congruence. }
        8: { intros b a q -> (r & _ & _ & Bad & _). apply False_rect,Bad. reflexivity. }
        8: { intros k i Bad. contradiction. }
        8: { intros k i h j Bad. contradiction. }
        8: { intros x (k & i & Bad & _). contradiction. }
        all: intros b r KG F; change (b = global_id 64) in KG; subst b; change (Some obj = Some r) in F; injection F as <-.
        - exact (headers_on _ _ _ _ _ Heap (global_id 64) obj I eq_refl).
        - intros x X. change (64 <= x < 80) in X. change (bytes t x = (if x <? 112 then 0 else mark 128 x) /\ 0 <= (if x <? 112 then 0 else mark 128 x) < 256). rewrite (proj2 (Z.ltb_lt x 112) ltac:(lia)). exact (payload_on _ _ _ _ _ Heap (global_id 64) obj I eq_refl x X).
        - exact (mapped_on _ _ _ _ _ Heap (global_id 64) obj I eq_refl).
        - exact (array_on _ _ _ _ _ Heap (global_id 64) obj I eq_refl).
        - intros x [Bad _]. contradiction Bad. reflexivity.
        - intros a P. now split.
        - reflexivity. }
      split.
      { intros x Range b r KG F; change (b = global_id 64) in KG; subst b. change (Some obj = Some r) in F. injection F as <-.
        change (98304 <= x < 131408 \/ 128 <= x < 152 \/ 256 <= x < 768) in Range.
        split; [right; change (80 <= x); lia|intros [Bad _]; apply Bad; reflexivity]. }
      split.
      { apply no_frames; [reflexivity|]. split; [intros k i Bad; contradiction|]. split; [intros k i Bad; contradiction|].
        intros b r KG F; change (b = global_id 64) in KG; subst b. change (Some obj = Some r) in F. injection F as <-.
        refine (registered root _ _ _ _ key (Cache 16 64) false eq_refl _). repeat split. }
      split; [intros n; exact I|]. split.
      * intros n g flag E. destruct (published_entry _ _ _ E) as [-> [-> ->]]. repeat split. exists obj. easy.
      * split; [exact origins|]. split.
        { split; [|split; [|split]].
          4: { split; [intros k i Bad|intros x (k & i & Bad & _)]; contradiction. }
          1: intros lw b flag.
          2,3: intros lw n.
          all: intros (d & r & a & KG & F & _ & NZ & _);
            change (d = global_id 64) in KG; subst d; exfalso; apply NZ; reflexivity. }
        split; [|apply empty_registration]. intros x X b r KG F; change (b = global_id 64) in KG; subst b. change (Some obj = Some r) in F. injection F as <-.
        split; [change (x < 48 \/ 80 <= x)|split; [intros [Bad _]|intros a q (o & _ & _ & Bad & _)]; exfalso; apply Bad; reflexivity].
        destruct X as [R|M|Frame|n g flag E R|g Bad|u b r a lw C D F P NZ].
        -- change (98304 <= x < 131408 \/ 128 <= x < 152 \/ 256 <= x < 768) in R. lia.
        -- pose proof (metadata_bounds x M). lia.
        -- destruct Frame as (p & o & Path & _). induction Path; [contradiction H; reflexivity|assumption].
        -- destruct (published_entry _ _ _ E) as (_ & -> & _). change (16 <= x < 32) in R. lia.
        -- contradiction.
        -- change (b = global_id 64) in D. subst b. contradiction NZ. reflexivity.
  - exact initial_history.
  - intros n b x H X. pose proof (bounds _ _ _ H X).
    change (~ (98304 <= x < 131408 \/ 128 <= x < 152 \/ 256 <= x < 768)). lia.
  - intros x. cbn [call_memory first initial m_bytes]. unfold mark. repeat destruct (_ =? _); destruct (x <? 112); lia.
  - split; intros b r F; destruct (LitLinks.one _ _ _ _ initial_history F) as [[-> ->]|[-> ->]]; vm_compute; easy.
  - reflexivity.
  - split; [intros n lk a items l flags [Bad|[]]; discriminate|exact (proj2 (proj1 published_hit))].
  - intros n [Copy (_ & g & Found)]. rewrite (copied _ Copy) in Found. discriminate.
  - intros n g sig [[Copy _] [Find _]]. rewrite (copied _ Copy) in Find. discriminate.
  - intros n [(f & b & d & args & [E|[]] & Block & Call) _]; injection E as <-.
    destruct Block as [<-|[]]. repeat destruct Call as [E|Call]; try contradiction; try discriminate;
      injection E as <- <- <-; (split; [reflexivity|eexists; reflexivity]).
  - intros n [Copy _]. rewrite (copied _ Copy). left. exists (Cache 16 64),false,obj. repeat split.
  - intros v t m [Region [Keep Agree]] Change. split; [|reflexivity].
    assert (Same : forall x, fixed x \/ 96 <= x < 128 -> bytes t x = bytes v x /\ mapped t x = mapped v x).
    { intros x R. apply Change. change (~ (98304 <= x < 131400 \/ 128+16 <= x < 128+24 \/ 256 <= x < 768)). unfold fixed in R. lia. }
    split; [|split; [|intros x X; rewrite (proj1 (Same x ltac:(right;lia))); apply Agree; auto]; intros x X; rewrite (proj1 (Same x (or_introl X))),(proj2 (Same x (or_introl X))); now apply Keep].
    destruct Region as (Rows & Map & Mark). unfold phase. rewrite (proj1 (Same 96 ltac:(right;lia))). split; [exact Rows|].
    split; intros x X; [rewrite (proj2 (Same x (or_intror X))); auto|rewrite (proj1 (Same x ltac:(right;lia))); auto].
  - intros v t m K ro arr b r a z value H _ _ Found _ Lo Hi Map Write.
    pose proof (LitLinks.range _ _ _ _ H Found). destruct H as [Region [Keep Agree]].
    split; [|reflexivity]. split.
    + eapply LitLinks.phase_move; [exact Region|reflexivity| |exact Map]. intros x X. rewrite Write. apply write_bytes_outside; lia.
    + split.
      * intros x Fix. rewrite Write,Map. unfold write_at. rewrite write_bytes_outside by (unfold fixed in Fix; lia). now apply Keep.
      * intros x X. rewrite Write. destruct (Agree x X) as (Eq & A & B). split; [|exact (conj A B)]. unfold write_at,write_bytes,store_bytes. cbn [m_bytes]. now rewrite Eq.
  - intros v t m K ro arr b r a p lw H Heap _ B Found _ _ NZ. contradiction (NZ (LitLinks.plain _ _ _ _ _ H Heap b r B Found)).
  - apply flat_locals; [reflexivity|]. intros g [E|[]]. injection E as <-. reflexivity.
  - apply sample_inline; reflexivity.
  - apply empty_confined.
Qed.
