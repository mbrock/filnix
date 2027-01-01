(** The root starts with an empty cache. We check its stack, incoming
    registers and global data before it runs the first [[getter]]. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics Validate Runtime ExternalCalls ExternalMachine.
From Backend Require Import Asm Abi Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow Amd64Checks Amd64Aux
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditInterface Amd64AuditCompiler Amd64AuditWorld Amd64GetterCache
  Gimso SelectRep SelectFootprint SelectRuntime SelectLocalSpace SelectTerms ImageViews.
From Backend Require LockHeap LockReady ViewCold SelectImportedExample SelectGetterExample LocatedMemory.
From Backend Require Import JointWorld JointSpace.
Import ListNotations PublishedData.
Local Open Scope Z_scope.
Definition root := at_file V JointFiles.root.
Definition md := JointFiles.source O.
Definition spec : interface.
Proof.
  let value := eval vm_compute in (function_interface (module_symbols md) JointFiles.Body.main) in
  lazymatch value with Some ?x => exact x end.
Defined.
Lemma bounds n b x : function_lower root n = Some b -> function_bytes root n b x -> 1024 <= x < 98304.
Proof.
  intros E X. change (JointFiles.lower n = Some b) in E. unfold JointFiles.lower in E.
  destruct X as [X|[_ X]]; repeat match type of E with context[if ?a then _ else _] => destruct a end;
    try discriminate; injection E as <-; lia.
Qed.
Lemma metadata_bounds x : metadata root x -> 1024 <= x < 98304.
Proof.
  intros [S|[(o & info & (k & At) & X)|[(n & b & H & B)|(b & Bad & _)]]]; try contradiction.
  - change (2064-16 <= x < 2064) in S. lia.
  - change (In (k,o,info) JointFiles.origins) in At.
    repeat destruct At as [E|At]; try contradiction; injection E as _ <- <-; lia.
  - exact (bounds _ _ _ H B).
Qed.
Lemma origins : origin_tables root md JointFiles.s.
Proof.
  split.
  - intros f [E|[E|[]]] which Kind; [injection E as <-|discriminate].
    destruct Kind as [<-|[<-|[]]]; eexists; eexists; (split;
      [first [left; reflexivity|right; left; reflexivity]|intros pl Lower; vm_compute in Lower; injection Lower as Eq; subst pl; vm_compute; easy]).
  - split.
    + intros o info (k & At). change (In (k,o,info) JointFiles.origins) in At.
      repeat destruct At as [E|At]; try contradiction; injection E as _ <- <-; vm_compute; easy.
    + intros x Meta. pose proof (metadata_bounds _ Meta). split.
      * change ((x <? 2^47-16) = true). apply Z.ltb_lt. lia.
      * change (~ (98304 <= x < 131400+8 \/ 128 <= x < 128+24 \/ 256 <= x < 768)). lia.
Qed.
Lemma copied n : copies_global md n -> n = key.
Proof.
  intros (f & b & d & [E|[E|[]]] & Block & Copy); [injection E as <-|discriminate].
  destruct Block as [<-|[]]. repeat destruct Copy as [E|Copy]; try contradiction; try discriminate. now injection E.
Qed.
Lemma entry : ready root md JointFiles.first.
Proof.
  constructor.
  - apply ready_admitted. split; [|split; [constructor|]].
    2: { intros g i [E|[E|[]]] Found; [injection E as <-|discriminate].
         change (Some spec = Some i) in Found. injection Found as <-. vm_compute. easy. }
    split; [now left|]. exists spec,(Amd64AuditWorld.World JointFiles.s memory (fun _ => false) (fun _ => CNone)).
    split; [vm_compute; reflexivity|]. do 3 (split; [reflexivity|]).
    split; [|split; [reflexivity|split; [intros i Member; contradiction|exact I]]].
    split.
    + constructor; [vm_compute; easy|reflexivity|vm_compute; easy|vm_compute; easy|left; vm_compute; easy|intros r Bad; contradiction].
    + split; [|split; [vm_compute; easy|split; [vm_compute; easy|split; [left; vm_compute; easy|intros x Range; change (98304 <= x < 131408 \/ 128 <= x < 152) in Range; change ((x <? 2^47-16) = true); apply Z.ltb_lt; lia]]]].
      exists (plain (fun _ => False)). split; [intros t Map Change; constructor; intros; contradiction|].
      split; [intros x Range b r Bad; contradiction|]. split.
      { apply no_frames; [reflexivity|]. split; [intros k i Bad; contradiction|].
        split; [intros k i Bad|intros b r Bad]; contradiction. }
      split; [intros n; exact I|]. split.
      * intros n g flag E. change (PublishedData.table n = Some (g,flag)) in E. unfold PublishedData.table in E.
        destruct (name_eqb n key); [|discriminate]. injection E as <- <-. split; [reflexivity|split; [reflexivity|intros Bad; exfalso; apply Bad; reflexivity]].
      * split; [exact origins|]. split.
        { split; [intros lw b flag (i & r & a & Bad & _); contradiction|].
          split; [intros lw n (i & r & a & Bad & _); contradiction|].
          split; [intros lw n (i & r & a & Bad & _); contradiction|].
          split; [intros k i Bad|intros x (k & i & Bad & _)]; contradiction. }
        split; [intros x W b r Bad; contradiction|apply empty_registration].
  - exact JointSpace.initial.
  - intros n b x H X. pose proof (bounds _ _ _ H X).
    change (~ (98304 <= x < 131408 \/ 128 <= x < 152 \/ 256 <= x < 768)). lia.
  - exact (initial_bytes _ _ _ LockReady.admitted).
  - exact (initial_regions _ _ _ LockReady.admitted).
  - reflexivity.
  - split.
    + intros n lk a items linkage flags [E|[E|[]]] F; [discriminate|]. injection E as <- <- <- <-.
      vm_compute in F. injection F as <- <-. eexists. split; reflexivity.
    + intros n g ro E x X. change (PublishedData.table n = Some (g,ro)) in E. unfold PublishedData.table in E.
      destruct (name_eqb n key); [|discriminate]. injection E as <- <-. change (16 <= x < 16+16) in X.
      change (~ (98304 <= x < 131408 \/ 128 <= x < 152 \/ 256 <= x < 768) /\
              ~ (98304 <= x < 131408 \/ 128 <= x < 152 \/ 256 <= x < 768)). lia.
  - intros n [Copy (_ & g & Found)]. rewrite (copied _ Copy) in Found. discriminate.
  - intros n g sig [[Copy _] [Find _]]. rewrite (copied _ Copy) in Find. discriminate.
  - intros n [(f & b & d & args & [E|[E|[]]] & Block & Call) _]; [injection E as <-|discriminate].
    destruct Block as [<-|[]]. repeat destruct Call as [E|Call]; try contradiction; try discriminate;
      injection E as <- <- <-; (split; [reflexivity|eexists; reflexivity]).
  - intros n [Copy (_ & _ & _ & No & _)]. rewrite (copied _ Copy) in No. discriminate.
  - intros v t m [Fix Low Head Global High Data] Change.
    assert (Eq : forall x, (x < 80 \/ 81904 <= x < 81936) \/ fixed x -> bytes t x = bytes v x /\ mapped t x = mapped v x).
    { intros x X. apply Change. change (~ (98304 <= x < 131400 \/ 144 <= x < 152 \/ 256 <= x < 768)). unfold fixed in X. lia. }
    split.
    + constructor; [intros x X; rewrite (proj1 (Eq x (or_intror X))), (proj2 (Eq x (or_intror X))); auto|
        intros x X; rewrite (proj2 (Eq x ltac:(unfold area in X; lia))); auto|intros x X; rewrite (proj1 (Eq x ltac:(left; lia))); auto|
        exact Global| |intros x X; rewrite (proj1 (Eq x ltac:(unfold data in X; lia))); auto].
      intros i r A. destruct (High _ _ A) as [G|[L|(B & C & Stamp)]]; auto. right. right. split; [exact B|]. split; [exact C|]. intros x X. rewrite (proj1 (Eq x ltac:(lia))). now apply Stamp.
    + change (LockHeap.generation (bytes t) 128 = LockHeap.generation (bytes v) 128). unfold LockHeap.generation,ViewCold.lock.
      now rewrite (proj1 (Eq 40 ltac:(left; lia))).
  - intros v t m K ro arr b r a z value H Heap Kept At _ Lo Hi Same Write.
    assert (Bounds : (64 <= a /\ a + Z.of_nat (size_bytes z) <= 80) \/ (81920 <= a /\ a + Z.of_nat (size_bytes z) <= 81936)).
    { destruct (retained _ _ _ _ _ _ _ H Heap Kept At) as [_ [[-> ->]|[-> ->]]]; [left|right]; now split. }
    destruct H as [Fix Low Head Global High Data].
    split.
    + constructor; [|now rewrite Same| |exact Global| |].
      * intros x X. rewrite Same,Write. unfold write_at. rewrite write_bytes_outside by (unfold fixed in X; lia). now apply Fix.
      * intros x X. rewrite Write. unfold write_at. rewrite write_bytes_outside by lia. now apply Head.
      * intros i u A. destruct (High _ _ A) as [G|[L|(B & C & Stamp)]]; auto. right. right. split; [exact B|]. split; [exact C|]. intros x X. rewrite Write. unfold write_at. rewrite write_bytes_outside by lia. now apply Stamp.
      * intros x X. destruct (Data x X) as (B & R & Aux & Atom). split.
        -- rewrite Write, <- write_at_store_bytes. unfold write_at,write_bytes. now rewrite B.
        -- split; [|now split]. unfold store_bytes. cbn [m_bytes]. destruct (_ && _)%bool; [|exact R]. apply Z.mod_pos_bound. lia.
    + change (LockHeap.generation (bytes t) 128 = LockHeap.generation (bytes v) 128). unfold LockHeap.generation,ViewCold.lock.
      rewrite Write. unfold write_at. rewrite write_bytes_outside by lia. reflexivity.
  - intros v t m K ro arr b r a p lw H Heap Auth Kept At _ _ NZ. exfalso. apply NZ.
    exact (proj1 (retained _ _ _ _ _ _ _ H Heap Kept At)).
  - apply flat_locals; [reflexivity|]. intros g [E|[E|[]]]; [injection E as <-; reflexivity|discriminate].
  - split; [vm_compute; easy|]. intros x X. change (256 <= x < 768) in X. split.
    + change ((x <? 2^47-16) = true). apply Z.ltb_lt. lia.
    + change (~ 98304 <= x < 131408). lia.
  - apply empty_confined.
Qed.
