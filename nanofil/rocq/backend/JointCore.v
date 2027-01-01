(** The root reserves enough space for the worker’s local. Calls into
    another file must also keep the suspended caller’s private bytes
    above the storage that the callee’s helpers can change. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Step Amd64Flow Amd64File Gimso SelectRep SelectRuntime SelectLocalSpace SelectTerms ImageViews SelectCrossEdge FunctionImage SelectImport SelectDriver SelectContext.
From Backend Require LinkedStack LinkedFrames LinkedRequests LinkedSupply.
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
Lemma services (available : bool) : LinkedSupply.services (extra:=[]) (raw available) units V providers locate relocate library below root first.
Proof.
  intros i D c how _ Frame _ r Used. assert (LinkedRequests.Fast (TAtom "inner") = r)
    by (destruct (indices i) as [->|[->|[->| ->]]]; vm_compute in Used |- *; tauto).
  subst r. exact (JointDeliver.returning available D i c how (TAtom "inner") Frame).
Qed.
Lemma on_stack (available : bool) : LinkedStack.on_stack (raw available) V providers root first.
Proof.
  apply LinkedFrames.on_stack; [reflexivity|exact JointSpace.stack_law|..].
  - intro i. apply (JointHonest.runtime available i empty_frame). intros x Bad. contradiction.
  - intros i c n v t Valid _ Call x [Low _] _. exact (JointHonest.untouched available i n v t x Valid Call Low).
Qed.
Lemma child (available : bool) : RuntimeAtChild (raw available) units V providers locate relocate root first.
Proof. apply LinkedStack.child, on_stack. Qed.
