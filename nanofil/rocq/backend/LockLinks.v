(** Each admitted caller puts its stack above the global object.
    Otherwise a private stack change could unmap one of the bytes
    that its own memory contract promises to keep mapped. *)
From Stdlib Require Import List Bool String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64File Amd64Checks Gimso SelectTerms SelectRep SelectRuntime SelectFootprint SelectHeap SelectCrossEdge
  SelectGetterExample SelectImportedExample FunctionImage ImageViews ViewFiles ViewReady ViewCold LockHeap LockHelpers LockSites.
From Backend Require PacketRoot LinkedIR.
Import ListNotations PublishedData.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Lemma bounds i D c : ready (W i D) (md i) c -> high (call_machine c) /\ high_frame D.
Proof.
  intro R. destruct (proj2 (proj1 (initial_call _ _ _ R))) as (spec & w & _ & _ & _ & E & (_ & _ & Room & Low & _) & _).
  set (s := call_machine c). set (a := limit s-stack_slack).
  assert (L : 0 <= a) by (unfold a,s; rewrite E; exact Low).
  assert (B : a+8 <= stack s) by (unfold a,s; rewrite E; exact Room).
  assert (T : tls s = 128).
  { pose proof (initial_generation _ _ _ R) as G. change (generation (bytes s) (tls s) = released) in G.
    unfold generation in G. destruct (Z.eqb_spec (tls s) 128); [auto|discriminate]. }
  assert (Lo : 80 <= a).
  { destruct (Z_lt_ge_dec a 80); [|lia]. set (v := mkMachine (regs s) (flags s) (bytes s) (fun x => if x =? a then false else mapped s x)).
    assert (Change : private_change s s v).
    { intros x Outside. split; [reflexivity|]. unfold v. cbn [mkMachine mapped]. destruct (Z.eqb_spec x a) as [->|]; [|reflexivity].
      exfalso. apply Outside. left. fold a. lia. }
    destruct (private_stable _ _ _ R _ _ _ (initial_history _ _ _ R) Change) as [[Map _] _].
    specialize (Map a ltac:(lia)). unfold v in Map. cbn [mkMachine mapped] in Map. rewrite Z.eqb_refl in Map. discriminate. }
  split; [unfold high; fold s a; lia|]. destruct (registered_confined _ _ _ R) as (thread & _ & C).
  intros x P. specialize (C x P). fold s in C. lia.
Qed.
Lemma stack_laws i D c : ready (W i D) (md i) c -> high (call_machine c) ->
  PacketRoot.stack_space (W i D) c /\ PacketRoot.overflow_backed (W i D) c.
Proof.
  intros R [Low _]. split.
  - intros v m Hist K ro arr Heap NoneIssued x Range. pose proof (shape _ _ _ _ _ Hist Heap) as S. split.
    + intros b r Keep Found. destruct Hist as (_ & _ & Regions & _). rewrite Regions in Found.
      destruct (only_object _ _ Found) as [-> ->]. destruct (S Keep) as [_ Null].
      split; [right; change (80 <= x); lia|]. split; [intros [Bad _]|intros a q (o & _ & _ & Bad & _)]; contradiction.
    + split; [intros lw cap Ref; contradiction (no_shadow _ _ _ _ _ Hist S _ _ Ref)|].
      intros (k & j & Held & _). contradiction (NoneIssued k j Held).
  - intros v m Hist x Range. pose proof (member i _ (proj1 (proj1 (initial_call _ _ _ R)))) as Fn.
    unfold PacketRoot.stack_end,PacketRoot.adapter in Range. rewrite Fn in Range. both i;
      change (stack (call_machine c)+8 <= x < stack (call_machine c)+8+8*0) in Range; lia.
Qed.
Lemma local_line i x p : line_at (SelectCrossEdge.addr (files i)) x = Some p -> locate x = Some (i,p).
Proof.
  intro Hit. apply Amd64File.located in Hit as [Bound <-].
  assert (All : forallb (fun q => match locate (ViewFiles.addr i q) with
    | Some (j,r) => if Fin.eq_dec i j then Nat.eqb q r else false | None => false end)
    (seq 0 (List.length (listing i))) = true) by (both i; vm_compute; reflexivity).
  apply forallb_forall with (x:=p) in All; [|rewrite in_seq; split; [lia|exact Bound]].
  change (locate (ViewFiles.addr i p) = Some (i,p)).
  destruct (locate _) as [[j r]|]; [|discriminate]. destruct (Fin.eq_dec i j); [|discriminate].
  apply Nat.eqb_eq in All. now subst.
Qed.

Theorem linked : image_links files locate (fun _ => 0%nat) reloc views2 (fun _ _ => None).
Proof.
  intros i D c. cbn zeta. intros (_ & [R|G] & _).
  2: { destruct (PacketRoot.Generic.initial_call _ _ _ G) as (_ & _ & _ & _ & _ & _ & Bad & _). discriminate. }
  change (ready (W i D) (md i) c) in R. destruct (bounds _ _ _ R) as [H DH].
  destruct (stack_laws _ _ _ R H) as [Space Back]. split.
  - split.
    + split; [intros n b Bad; discriminate|]. intros n f b d args _ Member Block Inst.
      apply member in Member. subst f. both i; destruct Block as [<-|[]]; [destruct Inst as [Bad|[]]; discriminate|contradiction].
    + split.
      * unfold packet_links. cbn zeta. intros site b vs t p u F thread D' j r [Bad _]. discriminate.
      * intros site b vs t p u F thread D' [Bad _]. discriminate.
  - split.
    + intros (_ & _ & _ & _ & f & b & a & Member & Block & Inst & _).
      apply member in Member. subst f. both i; destruct Block as [<-|[]]; [destruct Inst as [Bad|[]]; discriminate|contradiction].
    + split; [exact Space|]. split; [exact Back|]. split.
      * intros site b vs t p u F thread D' n j q [Bad _]. discriminate.
      * split; [intros site b vs t p u F thread D' n x [Bad _]; discriminate|split].
        -- split; [|apply separate_returns; exact local_line].
           intros j q n [Ne [Label _]] [(b & _ & _ & Bad & _)|(g & [Copy _] & _)]; [discriminate|].
           destruct (copied _ _ Copy) as [-> ->]. destruct (cases j) as [->| ->]; [contradiction|].
           change (Some 153%nat = Some q) in Label. injection Label as <-.
           split; [exact (LockHelpers.runtime dst D DH)|]. split; [|exact (LockSites.sites D c H)].
           intros d flag _ Row. change (Some (pair,false) = Some (d,flag)) in Row. injection Row as <- <-. split; reflexivity.
        -- split; [intros site b vs t p u F thread D' _ [Bad _]; discriminate|].
           split; [intros site b vs t p u F thread D' _ [[Bad _] _]; discriminate|].
           intros site b vs t p u F thread D' [[ [Bad _] _] _]. discriminate.
Qed.
