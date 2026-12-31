(** The image proof follows a call from its entry label. For a fast
    start, the checked history rules out every call that would need
    the fixed adapter rows. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRuntime SelectRep SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require DirectManifest NextChoice Joint DirectBuild Ownership Resolution LocalNested SelectReturn.
From Backend Require JointReceipt JointPacketReceipt.
From Backend Require JointFamilies JointAdapter JointStart JointRoot JointBuildFacts JointCallProof JointAudit MarkRoute GetterVisit JointStaying.
From Backend Require JointMoves PacketStep PacketNamed JointRemaining.
From Backend Require FixedActivation FixedAgreement RawReject BufferedOrigin BufferedEvent.
From Backend Require Indirect Rows JointVisits.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Definition all_families := forall count arms raw locate units relocate V providers library provide marks start first Linked Services,
  @JointFamilies.Families extra count arms raw locate units relocate V providers library provide marks start first Linked Services.
(** The gates still require [JointFamilies.plain]. We must remove that
    premise before enabling a pointer call that can start a packet child. *)
Theorem assemble_by {count} (arms : JointFamilies.tests count) raw locate units relocate V providers library provide marks start first Linked Services :
  all_families -> JointFamilies.Gates (extra:=extra) arms raw locate units relocate V providers library provide marks start first ->
  Rows.handles (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers start first Linked Services (JointFamilies.dyn arms) ->
  JointFamilies.Foreign (extra:=extra) raw locate units relocate V providers start first Linked Services (JointFamilies.ptr arms) ->
  JointFamilies.Select (extra:=extra) raw locate units relocate V providers start first Linked Services (JointFamilies.ptr arms) /\
  JointFamilies.Every (extra:=extra) raw locate units relocate V providers start first Linked Services (JointFamilies.ptr arms).
Proof.
  intros Families G Dynamic Foreign.
  pose proof G as (Good & _ & _ & Targets & _ & _ & _ & (Calls & _) & _).
  pose proof (Families count arms raw locate units relocate V providers library provide marks start first Linked Services) as Select.
  assert (Pop : JointFamilies.Pop (extra:=extra) raw V providers).
  { intros i D c l site xs o t. exact (LiveReturn.pop (extra:=extra) raw V providers i D c l site xs o t Targets). }
  pose proof (JointReceipt.direct (extra:=extra) raw locate units relocate V providers start first) as Direct.
  pose proof (JointPacketReceipt.packet (extra:=extra) raw locate units relocate V providers library provide marks start first Good Calls) as Packet.
  specialize (Select G Direct Pop
    (PacketNamed.named (extra:=extra) raw locate units relocate V providers library provide marks start first G Packet Pop)
    (GetterVisit.offer (extra:=extra) raw locate units relocate V providers start first)
    (JointCallProof.redirect (extra:=extra) raw locate units relocate V providers library marks)
    (JointCallProof.free (extra:=extra) raw locate units relocate V providers library marks)
    (JointCallProof.helpers raw locate relocate V providers first)
    (JointStaying.Thunk (extra:=extra) raw locate units relocate V providers library marks start first Linked Services)
    (JointStaying.Generic (extra:=extra) raw locate units relocate V providers library marks start first Linked Services) Dynamic).
  split; [exact Select|]. intros log i p u j q v rest D c how Move Why Here.
  destruct (JointVisits.classify (extra:=extra) raw locate units relocate V providers start first Linked Services
    log i p u j q v rest D c how Move Here) as (line & Line & [Named|Window]).
  2: { exact (Foreign log i p u j q v rest D c how line Move Why Here Line Window). }
  destruct (JointRemaining.remaining (extra:=extra) raw locate units relocate V providers library provide marks start first Linked Services
    G Select Direct Packet (GetterVisit.visit (extra:=extra) raw locate units relocate V providers start first)
    log i p u j q v rest D c how Move Why Here line Line Named)
    as (Override & Buffered & Getter & BufferedGetter & l & At & Form).
  destruct (PacketStep.entries (extra:=extra) raw locate units relocate V providers library provide marks start first G Packet Linked Services Select
    i D c how log p u j q v rest Move Why Here line Line Named) as [Gen Miss].
  destruct (JointCallProof.exclude (extra:=extra) (pointer:=JointFamilies.ptr arms) raw locate units relocate V providers start first Linked Services
    i D c how p u j q v rest l (Good j) At Form) as (Th & Fast & Ref).
  exact (conj Override (conj Th (conj Gen (conj Getter (conj Fast (conj Miss (conj Ref (conj Buffered BufferedGetter)))))))).
Qed.

(** A fast entry and a fixed adapter use the same induction once the
    caller supplies the stack mapping and the rows for its entry label. *)
Lemma run {count} (raw : Fin.t count -> file) locate units relocate V providers library provide marks start first :
  let files := NextChoice.image raw (DirectManifest.owner providers) V in
  let L := NextChoice.links files (DirectManifest.owner providers) in let W := at_file V start in
  all_families -> image_linked files locate units relocate -> direct_services files locate V ->
  JointFamilies.Gates (extra:=extra) JointFamilies.disabled raw locate units relocate V providers library provide marks start first ->
  Joint.LocalRoot raw V providers start first -> FixedActivation.admission W (files start) first ->
  honest W (rt (files start)) -> locate (SelectReturn.caller_pc (call_machine first)) = None ->
  returns_outside (addr (files start)) first -> globals files V (call_memory first) ->
  PacketRoot.stack_space W (BufferedOrigin.lender first) ->
  PrivateHeap.registered extra (call_memory first) ->
  (forall i, StackWindow.keeps (BufferedOrigin.lender first) (rt (files i))) ->
  safe_extended_roots (extra:=extra) files locate units relocate V L start first.
Proof.
  intros files L W Families Linked Services G Reserve Admission Honest Outside Returns Rows Separate Roots Keep.
  pose proof G as (Good & _ & _ & Targets & _ & _ & _ & (Calls & _) & _).
  assert (Foreign : JointFamilies.Foreign (extra:=extra) raw locate units relocate V providers start first Linked Services Joint.disabled).
  { intros log i p u j q v rest D c how l _ _ _ _ (os & x & off & _ & _ & Hit & _). discriminate. }
  destruct (assemble_by JointFamilies.disabled raw locate units relocate V providers library provide marks start first Linked Services
    Families G (Rows.empty (extra:=extra) Joint.disabled raw locate units relocate V providers start first Linked Services) Foreign) as [Select Every].
  exact (JointAdapter.adapter (extra:=extra) raw locate units relocate V providers start first Linked Services
    Keep
    Reserve Admission Rows (JointStart.begin (extra:=extra) raw locate units relocate V providers start first Admission Honest Outside Returns Separate Roots Linked Services Select)
    (JointAudit.audit (extra:=extra) raw locate units relocate V providers start first Linked Services Good)
    (JointMoves.labels (extra:=extra) raw locate units relocate V providers start first Linked Services)
    (JointMoves.inside (extra:=extra) raw locate units relocate V providers start first Linked Services)
    (JointMoves.choose (extra:=extra) raw locate units relocate V providers start first Linked Services) Every).
Qed.

(** Neither test accepts an item at the disabled setting. The original
    checker also rules out any history that carries a packet binding. *)
Lemma disabled_conditions {count} (raw : Fin.t count -> file) locate units relocate V providers library provide marks start first :
  JointFamilies.conditions (extra:=extra) JointFamilies.disabled raw locate units relocate V providers library provide marks start first <->
  Joint.JointChecked raw units V providers locate relocate library provide marks = true.
Proof.
  split; [intros [[Checked _] _]; exact Checked|intro Checked].
  split; [split; [exact Checked|unfold JointFamilies.restrictions; intros; reflexivity]|].
  split; [exact (RawReject.ordinary (extra:=extra) _ _ _ _ _ _ _ _ _ Checked start first)|].
  split; [unfold MarkRoute.routed; intros; discriminate|].
  split; [discriminate|apply Indirect.disabled].
Qed.

Theorem assemble : all_families -> Joint.supplied_image_roots (extra:=extra).
Proof.
  intros Families T base source listing points count Accepted choose H unit_at patches pairs V providers library provide marks start first
    raw owner files L locate units relocate W Resolve Place Providers Inventory Checked Library Services Honest Fixed Outside
    Rows Space Maps Loans Roots Reserve Load Runtime Supply.
  destruct (JointBuildFacts.world T base source listing points count Accepted choose H unit_at patches pairs V providers start first
    Resolve Place Library Outside) as (Good & Placed & Linked & Envs & Returns).
  pose proof (proj2 (disabled_conditions raw locate units relocate V providers library provide marks start first) Checked) as Conditions.
  pose proof Conditions as (_ & _ & Routed & _).
  assert (Protect : JointFamilies.Protected JointFamilies.disabled raw locate units relocate V providers library provide marks).
  { exact (MarkRoute.protected raw locate units relocate V providers library provide marks _ Joint.disabled Routed). }
  pose proof (LocalNested.next_targets files owner Good (fun _ => eq_refl)) as Targets.
  assert (G : JointFamilies.Gates (extra:=extra) JointFamilies.disabled raw locate units relocate V providers library provide marks start first).
  { split; [exact Good|]. split; [exact Placed|]. split; [exact Envs|]. split; [exact Targets|].
    split; [exact (JointRoot.laws _ _ _ _ _ Reserve)|]. split; [exact Providers|]. split; [exact Inventory|].
    split; [exact Conditions|].
    split; [exact Loans|]. split; [exact Load|]. split; [exact Runtime|].
    split; [exact Supply|]. split; [exact (Protect Checked Providers Good)|]. split; [intros; reflexivity|].
    intros i D c how Called Buffer. exfalso.
    pose proof (FixedAgreement.called (extra:=extra) files locate units relocate V L start first Good (ready_agreement _ _ _ Fixed)
      (RawReject.no_miss (extra:=extra) _ _ _ _ _ _ _ _ _ Checked) i D c how Called) as Plain. congruence. }
  pose proof (FixedActivation.fast_admission W (files start) first Fixed) as Admission.
  assert (Physical : BufferedOrigin.lender first = first).
  { unfold BufferedOrigin.lender. now rewrite (BufferedEvent.fixed _ _ _ Fixed). }
  assert (Keep : forall i, StackWindow.keeps (BufferedOrigin.lender first) (rt (files i))).
  { rewrite Physical. exact (fun i => proj1 (DirectBuild.on_helpers T H first (Ownership.number count i)) Maps). }
  assert (Separate : PacketRoot.stack_space W (BufferedOrigin.lender first)) by now rewrite Physical.
  exact (run raw locate units relocate V providers library provide marks start first Families Linked Services G
    Reserve Admission Honest Outside Returns Rows Separate Roots Keep).
Qed.
End PrivateRoots.
