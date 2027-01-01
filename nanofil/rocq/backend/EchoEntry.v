(** The two-file example needs a real starting call even though it has
    no heap objects. We check the argument registers, the stack and the
    runtime tables against the entry function's IR state. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics Validate Runtime ExternalCalls ExternalMachine.
From Backend Require Import Asm Abi Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow Amd64Checks Amd64Aux
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditInterface Amd64AuditCompiler Amd64AuditWorld Amd64GetterCache
  Gimso SelectRep SelectFootprint SelectRuntime SelectLocalSpace SelectTerms ImageViews.
From Backend Require LockHeap LockReady ViewCold SelectImportedExample SelectGetterExample LocatedMemory.
From Backend Require Import EchoFiles.
Import ListNotations.
Local Open Scope Z_scope.
Definition root := at_file V EchoFiles.root.
Definition md := EchoFiles.source O.
Definition spec : interface.
Proof.
  let value := eval vm_compute in (function_interface (module_symbols md) EchoFiles.Body.main) in
  lazymatch value with Some ?x => exact x end.
Defined.
Lemma bounds n b x : function_lower root n = Some b -> function_bytes root n b x -> 1024 <= x < 98304.
Proof.
  intros E X. change (EchoFiles.lower n = Some b) in E. unfold EchoFiles.lower in E.
  destruct X as [X|[_ X]]; repeat match type of E with context[if ?a then _ else _] => destruct a end;
    try discriminate; injection E as <-; unfold leafbase in X; lia.
Qed.
Lemma metadata_bounds x : metadata root x -> 1024 <= x < 98304.
Proof.
  intros [S|[(o & info & (k & At) & X)|[(n & b & H & B)|(b & Bad & _)]]]; try contradiction.
  - change (2064-16 <= x < 2064) in S. lia.
  - change (In (k,o,info) EchoFiles.origins) in At.
    repeat destruct At as [E|At]; try contradiction; injection E as _ <- <-; lia.
  - exact (bounds _ _ _ H B).
Qed.
Lemma origins : origin_tables root md EchoFiles.s.
Proof.
  split.
  - intros f [E|[]] which Kind; injection E as <-.
    destruct Kind as [<-|[<-|[]]]; eexists; eexists; (split;
      [first [left; reflexivity|right; left; reflexivity]|intros pl Lower; vm_compute in Lower; injection Lower as Eq; subst pl; vm_compute; easy]).
  - split.
    + intros o info (k & At). change (In (k,o,info) EchoFiles.origins) in At.
      repeat destruct At as [E|At]; try contradiction; injection E as _ <- <-; vm_compute; easy.
    + intros x Meta. pose proof (metadata_bounds _ Meta). split.
      * reflexivity.
      * change (~ (98304 <= x < 131400+8 \/ 128 <= x < 128+24 \/ 256 <= x < 768)). lia.
Qed.
Lemma copied n : copies_global md n -> n = TAtom "leaf"%string.
Proof.
  intros (f & b & d & [E|[]] & Block & Copy); injection E as <-.
  destruct Block as [<-|[]]. repeat destruct Copy as [E|Copy]; try contradiction; try discriminate. now injection E.
Qed.
Lemma entry : ready root md EchoFiles.first.
Proof.
  constructor.
  - apply ready_admitted. split; [|split; [constructor|]].
    2: { intros g i [E|[]] Found; injection E as <-.
         change (Some spec = Some i) in Found. injection Found as <-. vm_compute. easy. }
    split; [now left|]. exists spec,(Amd64AuditWorld.World EchoFiles.s ArenaEntry.m (fun _ => false) (fun _ => CNone)).
    split; [vm_compute; reflexivity|]. do 3 (split; [reflexivity|]).
    split; [|split; [reflexivity|split; [intros i Member; contradiction|exact I]]].
    split.
    + constructor; [vm_compute; easy|reflexivity|vm_compute; easy|vm_compute; easy|left; vm_compute; easy|intros r Bad; contradiction].
    + split; [|split; [vm_compute; easy|split; [vm_compute; easy|split; [left; vm_compute; easy|reflexivity]]]].
      exists (plain (fun _ => False)). split; [intros t Map Change; constructor; intros; contradiction|].
      split; [intros x Range b r Bad; contradiction|]. split.
      { apply no_frames; [reflexivity|]. split; [intros k i Bad; contradiction|].
        split; [intros k i Bad|intros b r Bad]; contradiction. }
      split; [intros n; exact I|]. split.
      * intros; discriminate.
      * split; [exact origins|]. split.
        { split; [intros lw b flag (i & r & a & Bad & _); contradiction|].
          split; [intros lw n (i & r & a & Bad & _); contradiction|].
          split; [intros lw n (i & r & a & Bad & _); contradiction|].
          split; [intros k i Bad|intros x (k & i & Bad & _)]; contradiction. }
        split; [intros x W b r Bad; contradiction|apply empty_registration].
  - split; [reflexivity|intros; now split].
  - intros n b x H X. pose proof (bounds _ _ _ H X).
    change (~ (98304 <= x < 131408 \/ 128 <= x < 152 \/ 256 <= x < 768)). lia.
  - exact (initial_bytes _ _ _ arena_ready).
  - exact (initial_regions _ _ _ arena_ready).
  - reflexivity.
  - split; [intros n lk a items l flags [Bad|[]]; discriminate|intros; discriminate].
  - intros n [Copy (_ & g & Found)]. rewrite (copied _ Copy) in Found. discriminate.
  - intros n g sig [[Copy _] [Find _]]. rewrite (copied _ Copy) in Find. discriminate.
  - intros n [(f & b & d & args & [E|[]] & Block & Call) _]; injection E as <-.
    destruct Block as [<-|[]]. repeat destruct Call as [E|Call]; try contradiction; try discriminate;
      injection E as <- <- <-; (split; [reflexivity|eexists; reflexivity]).
  - intros n [Copy _]. rewrite (copied _ Copy). right. split; [reflexivity|eexists; reflexivity].
  - intros v t m [Region Keep] Change. split; [|reflexivity]. split; [exact Region|].
    intros x Fix. destruct (Change x) as [B M].
    + change (~ (98304 <= x < 131400 \/ 128+16 <= x < 128+24 \/ 256 <= x < 768)). unfold fixed in Fix. lia.
    + rewrite B,M. exact (Keep x Fix).
  - intros v t m K ro arr b obj a z value [Region _] _ _ Found. rewrite Region in Found. discriminate.
  - intros v t m K ro arr b obj a p lw [Region _] _ _ _ Found. rewrite Region in Found. discriminate.
  - apply flat_locals; [reflexivity|]. intros g [E|[]]. injection E as <-. reflexivity.
  - apply sample_inline; reflexivity.
  - apply empty_confined.
Qed.
