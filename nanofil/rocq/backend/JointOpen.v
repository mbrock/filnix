(** Ordinary instructions and compiled getters complete the proof for
    variadic bodies. We use the same instruction families whether the
    first call enters the fast function or its public adapter. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Layout Regs Amd64Machine Amd64Flow Amd64File Amd64AuditCompiler Amd64Compiled
  Located Gimso SelectTerms SelectRuntime SelectCrossEdge FunctionImage ImageViews SelectDriver SelectRouting SelectFamilies.
From Backend Require AdapterEntry Joint JointFamilies JointInvariant LinkedIR BufferedOrigin PacketRoot NextChoice DirectManifest LibraryOffer
  DirectGetter Dispatch AdapterSplit AdapterPointer AdapterWide RootSilent AdapterReturn AdapterLocal AdapterFree AdapterNamed
  JointPacketReceipt JointAssembly Join FixedExternal SelectRun SendCut PushPlan
  GetterVisit JointReceipt JointCallProof JointStaying LiveReturn.
Import ListNotations.
Local Open Scope string_scope.

Section PrivateRoots.
Context {extra : list Values.ptr}.
Definition rows := forall count (arms : JointFamilies.tests count) (raw : Fin.t count -> file) locate units relocate V providers provide start first,
  let files := NextChoice.image raw (DirectManifest.owner providers) V in
  forall (Linked:image_linked files locate units relocate) (Services:direct_services files locate V) evidence,
  (forall i, built (files i)) ->
  (forall i D c p n u accept, let line := ins0 "call" [plt (getter_symbol (name_text n))] in
    JointInvariant.request (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers start first i D BufferedOrigin.ordinary c p line u accept ->
    SelectRun.request (policy_of (SendCut.mode (extra:=extra) raw V providers (JointFamilies.ptr arms) locate units relocate start first evidence Linked Services i D BufferedOrigin.ordinary)) c p line u accept) ->
  JointFamilies.GetOffer (extra:=extra) raw locate units relocate V providers start first ->
  forall i D c (test:PacketRoot.adapter c = true) os, let A := files i in let md := program A in
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first i D c BufferedOrigin.ordinary ->
  force_pieces (module_code_allocated md) = Some os ->
  forall (a:addresses (rt A) (output_lines os)) (m:routing a),
  A = File md (output_lines os) (rt A) a (env A) (table A) ->
  policy_of m = policy_of (SendCut.mode (extra:=extra) raw V providers (JointFamilies.ptr arms) locate units relocate start first evidence Linked Services i D BufferedOrigin.ordinary) ->
  AdapterSplit.row (extra:=extra) raw V providers i D c os a m (fun x => Dispatch.handles md x = true) /\
  AdapterSplit.row (extra:=extra) raw V providers i D c os a m (fun x => DirectGetter.accepts (provide i) os md x = true /\
    DirectGetter.supply files locate relocate V i D (BufferedOrigin.lender c) (provide i)).

(** A getter visits another file without starting a child. A named
    call starts a child with an ordinary binding. These are the two
    facts that the adapter needs about the return policy. *)
Theorem cases_by {count} {arms : JointFamilies.tests count} raw locate units relocate V providers library provide marks start first
    Linked Services evidence (Open : rows)
    (G : SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks start first)
    (Ordinary : SendCut.ordinary (extra:=extra) raw V providers evidence)
    (Getter : forall i D c p n u accept, let line := ins0 "call" [plt (getter_symbol (name_text n))] in
      JointInvariant.request (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers start first i D BufferedOrigin.ordinary c p line u accept ->
      SelectRun.request (policy_of (SendCut.mode (extra:=extra) raw V providers (JointFamilies.ptr arms) locate units relocate start first evidence Linked Services i D BufferedOrigin.ordinary)) c p line u accept) :
  AdapterSplit.cases_by (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first Linked Services evidence.
Proof.
  pose proof G as (Good & _ & _ & Targets & _ & _ & _ & Pass & _).
  assert (Pop : JointFamilies.Pop (extra:=extra) raw V providers).
  { intros j d b l site xs o t. exact (LiveReturn.pop (extra:=extra) raw V providers j d b l site xs o t Targets). }
  pose proof (GetterVisit.offer (extra:=extra) raw locate units relocate V providers start first) as Offer.
  pose proof (JointPacketReceipt.packet (extra:=extra) raw locate units relocate V providers library provide marks start first Good Pass) as Packet.
  intros i D c Test os A Entry Built a m Eq Policy.
  destruct (Open count arms raw locate units relocate V providers provide start first Linked Services evidence Good Getter Offer
    i D c Test os Entry Built a m Eq Policy) as [Plain Get].
  pose proof Entry as (_ & _ & _ & Honest & _).
  pose proof (linked_origins _ _ Honest) as Origins.
  set (files := NextChoice.image raw (DirectManifest.owner providers) V).
  set (E := LinkedIR.E_link_roots extra (NextChoice.links files (DirectManifest.owner providers))).
  set (w := active_world V i D).
  split; [intro d; exact (AdapterPointer.pointer E w (program A) os a (env A) m c d Test Origins)|].
  split; [exact (AdapterWide.resume E w (program A) os a (env A) m c Test Origins Built)|].
  split; [exact (RootSilent.silent E w (program A) os a (env A) m c Test Built)|].
  split; [exact Plain|].
  split; [exact (AdapterReturn.local_return (extra:=extra) raw locate units relocate V providers start first i D c os a m (Good i) Test Entry Built)|].
  split; [exact Get|].
  split; [exact (AdapterLocal.local_call (extra:=extra) raw locate units relocate V providers library provide marks start first Linked Services i D c os a m evidence G Test Entry Built Policy)|].
  split; [exact (AdapterFree.row_by (extra:=extra) raw locate units relocate V providers i D c Linked Honest Test os a m Built Eq (f_equal SelectRun.leaves Policy))|].
  exact (AdapterNamed.row (extra:=extra) raw locate units relocate V providers i D c library provide marks start first Linked Services
    evidence Ordinary (Getter i D c) G Packet Pop Offer
    (JointStaying.Generic (extra:=extra) raw locate units relocate V providers library marks start first Linked Services)
    (JointCallProof.redirect (extra:=extra) raw locate units relocate V providers library marks)
    (JointReceipt.direct (extra:=extra) raw locate units relocate V providers start first)
    (JointStaying.Thunk (extra:=extra) raw locate units relocate V providers library marks start first Linked Services)
    Entry Test os a m Built Eq Policy).
Qed.

Theorem families : rows -> JointAssembly.all_families (extra:=extra).
Proof.
  intro Open.
  intros count arms raw locate units relocate V providers library provide marks start first Linked Services
    G Direct Pop Named Offer Redirect Free Helpers Thunk Generic (FixedRows & AdapterRows & BufferedRows).
  pose proof G as (Good & _ & _ & _ & _ & _ & _ & (Pass & _) & _).
  pose proof (JointPacketReceipt.packet (extra:=extra) raw locate units relocate V providers library provide marks start first Good Pass) as Packet.
  refine (Join.selection (extra:=extra) raw locate units relocate V providers library provide marks start first Linked Services G FixedRows Offer Helpers
    (FixedExternal.external (extra:=extra) raw locate units relocate V providers library provide marks start first Linked Services G Free Direct Packet Offer Pop Redirect)
    (AdapterEntry.adapter (extra:=extra) raw locate units relocate V providers library provide marks start first Linked Services G Helpers
      (AdapterSplit.restart (extra:=extra) raw locate units relocate V providers library provide marks start first Linked Services G AdapterRows Free _))).
  exact (cases_by raw locate units relocate V providers library provide marks start first Linked Services
    (PushPlan.actual (extra:=extra) raw V providers) Open
    (SendCut.named_before raw V providers _ _ _ _ _ _ _ _ (JointFamilies.before_rows arms _ _ _ _ _ _ _ _ _ _ _ G))
    (fun _ _ _ _ _ _ proof => proof) (fun _ _ _ _ _ _ _ request => request)).
Qed.

Theorem closes : rows -> Joint.supplied_image_roots (extra:=extra).
Proof. intro Open. exact (JointAssembly.assemble (extra:=extra) (families Open)). Qed.
End PrivateRoots.
