(** Both outcomes of packet promotion satisfy every premise of the proposed
    image theorem. We apply that proposition as a hypothesis here. These
    examples do not establish the proposition for arbitrary images. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Step Amd64Flow Amd64File Gimso SelectRep SelectRuntime SelectTerms ImageViews SelectCrossEdge FunctionImage.
From Backend Require DirectGrants DirectManifest NextChoice Ownership BufferedOrigin DirectEntry PacketManifest Resolution ResolutionControl Placement SelectReturn ImageExtended.
From Backend Require Import JointFiles JointWorld Joint.
From Backend Require LinkedLoans StackWindow.
From Backend Require JointBase JointSpace JointEntry JointLoans JointHonest JointDeliver JointPacket JointCore JointServices.
Import ListNotations.
Local Open Scope Z_scope.
Lemma supply (available : bool) : Supply (raw available) units V providers locate relocate library provide below root first.
Proof.
  intros i D c how A _ Frame Source. split; [intros n Bad; discriminate|]. split; [|exact (JointCore.grants available i D c how Frame)].
  intro Buffered. refine (LinkedLoans.loans (raw available) V providers first locate relocate i D c how
    (JointLoans.guarded available) _ Frame Source).
  intros d n v High. change (high (call_machine (BufferedOrigin.lender d))). now rewrite StackWindow.machine_of_lender.
Qed.
Lemma resolved : Resolution.check T 0 lines points 4 ResolutionControl.same patch choose = true.
Proof. vm_compute. reflexivity. Qed.
Lemma placed_ok : Placement.check T 0 source lines points 4 ResolutionControl.same (Resolution.resolve T patch) [] = true.
Proof. vm_compute. reflexivity. Qed.
Lemma providers_ok (available : bool) : PacketManifest.providers_ok (raw available) units V providers locate relocate = true.
Proof. vm_compute. reflexivity. Qed.
Lemma entries (available : bool) : forallb (fun i => DirectEntry.check V first i (program ((files available) i))) (Ownership.enumerate 4) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma checked (available : bool) : JointChecked (raw available) units V providers locate relocate library provide below = true.
Proof. vm_compute. reflexivity. Qed.
Lemma outside : locate (SelectReturn.caller_pc (call_machine first)) = None.
Proof. vm_compute. reflexivity. Qed.
Definition safe (available : bool) := ImageExtended.safe_extended (files available) locate units relocate V (NextChoice.links (files available) (DirectManifest.owner providers)) root first.
Theorem instance (available : bool) : supplied_image -> safe available.
Proof.
  intro JointLaw.
  exact (JointLaw T 0 source lines points 4%nat accepted choose (runtime available)
    ResolutionControl.same patch [] V providers library provide below root first
    resolved placed_ok (providers_ok available) (entries available) (checked available)
    (JointBase.sound available) (JointServices.services available) (JointCore.start available)
    JointEntry.entry outside (JointBase.globals available) JointSpace.stack_law (JointBase.maps available)
    (JointLoans.guarded available) (JointCore.local_root available) (JointPacket.packet available)
    (JointCore.child available) (supply available)).
Qed.
