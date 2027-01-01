(** The root reserves enough space for the worker’s local. Calls into
    another file must also keep the suspended caller’s private bytes
    above the storage that the callee’s helpers can change. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Step Amd64Flow Amd64File Gimso SelectRep SelectRuntime SelectLocalSpace SelectTerms ImageViews SelectCrossEdge FunctionImage SelectImport SelectDriver SelectContext.
From Backend Require DirectGrants LinkedStack LinkedFrames.
From Backend Require Import JointFiles JointWorld JointBase Joint.
From Backend Require JointSpace JointEntry JointHonest JointDeliver JointPacket.
Import ListNotations.
Local Open Scope Z_scope.
Lemma local_root (available : bool) : LocalRoot (raw available) V providers root first.
Proof.
  intros _ m w. split; [exact (JointSpace.view_law available)|]. split; [|exact (conj (ids available) (sources available))].
  change (SelectLocalSpace.room (2^47,2^48) PublishedData.memory 33112). do 4 (split; [vm_compute; easy|]).
  intros x X i r R _. destruct (SelectGetterExample.only_object _ _ R) as [-> ->]. right. change (64 < x /\ 80 <= x). lia.
Qed.
Lemma start (available : bool) : honest (at_file V root) (JointFiles.rt available root).
Proof. apply (JointHonest.runtime available root empty_frame). intros x Bad. contradiction. Qed.
Lemma grants (available : bool) i D c how : DirectGrants.frame first (call_machine c) -> forall x, In x (items (program ((files available) i))) ->
  grant (raw available) units V providers locate relocate library below i D c how x.
Proof.
  intros Frame x Member. unfold grant. cbn zeta.
  assert (All : forallb (fun y => match choose_route (raw available) units V providers locate relocate library below i y with
    | internal | compiled | redirect => true | _ => false end) (items (program ((files available) i))) = true)
    by (destruct (indices i) as [->|[->|[->| ->]]]; vm_compute; reflexivity).
  apply forallb_forall with (x:=x) in All; [|exact Member]. destruct (choose_route _ _ _ _ _ _ _ _ _ _); try discriminate; try exact I.
  intros n sig d args _ _. exact (JointDeliver.returning available D i c how n Frame).
Qed.
Lemma child (available : bool) : RuntimeAtChild (raw available) units V providers locate relocate root first.
Proof.
  apply LinkedStack.child, LinkedFrames.on_stack; [reflexivity|exact JointSpace.stack_law|..].
  - intro i. apply (JointHonest.runtime available i empty_frame). intros x Bad. contradiction.
  - intros i c n v t Valid _ Call x [Low _] _. exact (JointHonest.untouched available i n v t x Valid Call Low).
Qed.
