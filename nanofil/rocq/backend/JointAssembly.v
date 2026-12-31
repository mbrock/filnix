(** The linked image is safe if every instruction and call family
    meets its obligations. The hypothesis [all_families] remains
    unproved. We show how those proofs would fit together without
    adding any requirements to the loader. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRuntime SelectRep SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require DirectManifest NextChoice Joint DirectBuild Ownership Resolution LocalNested SelectReturn.
From Backend Require JointReceipt JointPacketReceipt.
From Backend Require JointFamilies JointAdapter JointStart JointRoot JointBuildFacts JointCallProof JointAudit MarkRoute GetterVisit JointStaying.
From Backend Require JointMoves PacketStep PacketNamed JointRemaining.
Definition all_families := forall count raw locate units relocate V providers library provide marks start first Linked Services,
  @JointFamilies.Families count raw locate units relocate V providers library provide marks start first Linked Services.
Theorem assemble : all_families -> Joint.supplied_image.
Proof.
  intros Families T base source listing points count Accepted choose H unit_at patches pairs V providers library provide marks start first
    raw owner files L locate units relocate W Resolve Place Providers Inventory Checked Library Services Honest Fixed Outside
    Rows Space Maps Loans Reserve Load Runtime Supply.
  destruct (JointBuildFacts.world T base source listing points count Accepted choose H unit_at patches pairs V providers start first
    Resolve Place Library Outside) as (Good & Placed & Linked & Envs & Returns).
  pose proof (Families count raw locate units relocate V providers library provide marks start first Linked Services) as Select.
  assert (Protect : JointFamilies.Protected raw locate units relocate V providers library provide marks).
  { exact (MarkRoute.protected raw locate units relocate V providers library provide marks). }
  pose proof (LocalNested.next_targets files owner Good (fun _ => eq_refl)) as Targets.
  assert (G : JointFamilies.Gates raw locate units relocate V providers library provide marks start first).
  { split; [exact Good|]. split; [exact Placed|]. split; [exact Envs|]. split; [exact Targets|].
    split; [exact (JointRoot.laws _ _ _ _ _ Reserve)|]. split; [exact Providers|]. split; [exact Inventory|].
    split; [exact Checked|]. split; [exact Loans|]. split; [exact Load|]. split; [exact Runtime|].
    split; [exact Supply|]. split; [exact (Protect Checked Providers Good)|intros; reflexivity]. }
  assert (Pop : JointFamilies.Pop raw V providers).
  { intros i D c l site xs o t. exact (LiveReturn.pop raw V providers i D c l site xs o t Targets). }
  pose proof (JointReceipt.direct raw locate units relocate V providers start first) as Direct.
  pose proof (JointPacketReceipt.packet raw locate units relocate V providers library provide marks start first Good Checked) as Packet.
  specialize (Select G Direct Pop
    (PacketNamed.named raw locate units relocate V providers library provide marks start first G Packet Pop)
    (GetterVisit.offer raw locate units relocate V providers start first)
    (JointCallProof.redirect raw locate units relocate V providers library marks)
    (JointCallProof.free raw locate units relocate V providers library marks)
    (JointCallProof.helpers raw locate relocate V providers first)
    (JointStaying.Thunk raw locate units relocate V providers library marks start first Linked Services)
    (JointStaying.Generic raw locate units relocate V providers library marks start first Linked Services)).
  refine (JointAdapter.adapter raw locate units relocate V providers start first Linked Services
    (fun i => proj1 (DirectBuild.on_helpers T H first (Ownership.number count i)) Maps)
    Reserve Fixed Rows (JointStart.begin raw locate units relocate V providers start first Fixed Honest Outside Returns Space Linked Services Select)
    (JointAudit.audit raw locate units relocate V providers start first Linked Services Good)
    (JointMoves.labels raw locate units relocate V providers start first Linked Services)
    (JointMoves.inside raw locate units relocate V providers start first Linked Services)
    (JointMoves.choose raw locate units relocate V providers start first Linked Services) _).
  intros log i p u j q v rest D c how Move Why Here.
  destruct (JointRemaining.remaining raw locate units relocate V providers library provide marks start first Linked Services
    G Select Direct Packet (GetterVisit.visit raw locate units relocate V providers start first)
    log i p u j q v rest D c how Move Why Here)
    as (Override & Buffered & Getter & BufferedGetter & l & At & Form).
  destruct (PacketStep.entries raw locate units relocate V providers library provide marks start first G Packet Linked Services Select
    i D c how log p u j q v rest Move Why Here) as [Gen Miss].
  destruct (JointCallProof.exclude raw locate units relocate V providers start first Linked Services
    i D c how p u j q v rest l (Good j) At Form) as (Th & Fast & Ref).
  exact (conj Override (conj Th (conj Gen (conj Getter (conj Fast (conj Miss (conj Ref (conj Buffered BufferedGetter)))))))).
Qed.
