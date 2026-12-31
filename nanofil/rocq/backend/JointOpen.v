(** Ordinary instructions and compiled getters complete the proof for
    variadic bodies. We use the same instruction families whether the
    first call enters the fast function or its public adapter. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Regs Amd64Machine Amd64Flow Amd64File Amd64AuditCompiler Amd64Compiled
  Located Gimso SelectTerms SelectRuntime SelectCrossEdge FunctionImage ImageViews SelectDriver SelectRouting SelectFamilies.
From Backend Require AdapterEntry Joint JointFamilies JointInvariant LinkedIR BufferedOrigin PacketRoot NextChoice DirectManifest LibraryOffer
  DirectGetter Dispatch AdapterSplit AdapterPointer AdapterWide RootSilent AdapterReturn AdapterLocal AdapterFree AdapterNamed
  JointPacketReceipt JointAssembly Join FixedExternal SelectRun.

Section PrivateRoots.
Context {extra : list Values.ptr}.
Definition rows := forall count arms (raw : Fin.t count -> file) locate units relocate V providers library provide marks start first,
  let files := NextChoice.image raw (DirectManifest.owner providers) V in
  forall (Linked:image_linked files locate units relocate) (Services:direct_services files locate V),
  JointFamilies.Gates (extra:=extra) arms raw locate units relocate V providers library provide marks start first ->
  JointFamilies.GetOffer (extra:=extra) raw locate units relocate V providers start first ->
  forall i D c (test:PacketRoot.adapter c = true) os, let A := files i in let md := program A in
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first i D c BufferedOrigin.ordinary ->
  force_pieces (module_code_allocated md) = Some os ->
  forall (a:addresses (rt A) (output_lines os)) (m:routing a),
  A = File md (output_lines os) (rt A) a (env A) (table A) ->
  policy_of m = policy_of (JointInvariant.mode (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers start first Linked Services i D BufferedOrigin.ordinary) ->
  AdapterSplit.row (extra:=extra) raw V providers i D c os a m (fun x => Dispatch.handles md x = true) /\
  AdapterSplit.row (extra:=extra) raw V providers i D c os a m (fun x => DirectGetter.accepts (provide i) os md x = true /\
    DirectGetter.supply files locate relocate V i D (BufferedOrigin.lender c) (provide i)).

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
  intros i D c Test os A Entry Built a m Eq Policy.
  destruct (Open count arms raw locate units relocate V providers library provide marks start first Linked Services G Offer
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
  split; [exact (AdapterReturn.local_return (extra:=extra) raw locate units relocate V providers library provide marks start first i D c os a m G Test Entry Built)|].
  split; [exact Get|].
  split; [exact (AdapterLocal.local_call (extra:=extra) raw locate units relocate V providers library provide marks start first Linked Services i D c os a m G Test Entry Built Policy)|].
  split; [exact (AdapterFree.row_by (extra:=extra) raw locate units relocate V providers i D c Linked Honest Test os a m Built Eq (f_equal SelectRun.leaves Policy))|].
  exact (AdapterNamed.row (extra:=extra) raw locate units relocate V providers i D c library provide marks start first Linked Services
    G Packet Pop Offer Generic Redirect Direct Thunk Entry Test os a m Built Eq Policy).
Qed.

Theorem closes : rows -> Joint.supplied_image_roots (extra:=extra).
Proof. intro Open. exact (JointAssembly.assemble (extra:=extra) (families Open)). Qed.
End PrivateRoots.
