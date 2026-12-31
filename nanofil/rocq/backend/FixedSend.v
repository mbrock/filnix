(** After filling the thread buffer, the caller reads the destination
    from the function object. We show that this address selects the
    checked provider and that only this caller can receive the result. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRuntime SelectImport SelectRep SelectFile
  SelectCrossEdge SelectIndirectLink FunctionImage ImageViews SelectContext FileCuts NextChoice Located OpenLocated SelectDriver.
From Backend Require NextBranch BufferedOrigin SelectLibrarySpan SelectThunkPacket
  LinkedIR SelectCrossProtect PacketRoot SelectFramedSafety LibraryOffer.
From Backend Require JointInvariant JointFamilies Joint SelectLibrary BufferedEvent DirectManifest.
From Backend Require CallerCut PacketNamed.
Import ListNotations.
Local Open Scope Z_scope.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Send.
Context {count:nat}.
Context {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable units : id -> nat.
Variable V : @views count.
Variable providers : list (name * id).
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Let provider := DirectManifest.owner providers.
Let files := NextChoice.image raw provider V.
Let L := NextChoice.links files provider.
Let E := LinkedIR.E_link_roots extra L.
Variable i : id.
Variable D : footprint.
Let A := files i.
Let w := active_world V i D.
Variable site : call_site.
Variable sig : Z.
Let n := site_name site.
Let args := site_args site.
Let tag := SigNumber sig.
Variable entry send : nat.
Let p := (send + List.length (SelectThunkPacket.setup args))%nat.
Let k := address_of (addr A) (S p).
Hypothesis Built : forall j, built (files j).
Hypothesis Check : NextChoice.check files provider locate relocate V i site sig = true.
Hypothesis Load : NextChoice.loader files provider locate relocate V i site sig.
Hypothesis At : label_pc (code A) (SelectLibrarySpan.symbol_for n tag) = Some entry.
Hypothesis Send : SelectLibrarySpan.send_pc (code A) n tag args entry = Some send.
Variable start : id.
Variable first : function_call.

Definition answer c l u b xs F childD j (v : machine) :=
      SelectCrossProtect.slots_at (BufferedOrigin.lender c) v /\ exists o t,
      let child := invoke b xs (lc_mem l) u k in
      PacketRoot.packet_delivery E (fun K => SelectFramedSafety.returned_slots (rebind w childD) F child v K t)
        F (rebind w childD) (env (files j)) child k v o t /\ Joint.receipt (extra:=extra) raw V providers i D l site xs o t.

Definition sent c l u b xs F childD := exists j, provider n = Some j /\
  JointInvariant.remote (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers start first i D BufferedOrigin.ordinary c p generic_line u
    (answer c l u b xs F childD j).

(** The checker tests the continuation immediately after the setup
    and the indirect call. A request at an arbitrary address would
    not tell us whether another file shares that continuation. *)
Lemma transmit c l u b xs F thread childD :
  BufferedOrigin.generic_ask w (program A) (addr A) (table A) c BufferedOrigin.ordinary site b xs (lc_mem l) p u F thread childD ->
  pushable files i p u ->
  (forall j q r, getter_route files locate i j r n -> defines_packet (files j) site -> generic_route L A (files j) site b q ->
    unique_line files locate i (S p) -> JointInvariant.offer (extra:=extra) raw locate units relocate V providers start first i D j q
      BufferedOrigin.ordinary c p generic_line u (answer c l u b xs F childD j)) ->
  sent c l u b xs F childD.
Proof.
  intros Ask Push Offer.
  pose proof Ask as (Row & Fast & _ & Pin & Mem & _).
  destruct (NextBranch.static raw provider locate relocate V i site sig entry send Built Check At Send)
    as (j & binding & q & r & obj & Hit & _ & Lower & Owner & Miss & Located & Get & Def & Route & [Unique _] & _).
  change (table A n = Some binding) in Hit. fold n in Row. rewrite Row in Hit. injection Hit as <-.
  pose proof Route as (_ & _ & Found & Label & Pc).
  pose proof Pc as Dest. rewrite Label in Dest.
  destruct (Load Check j obj (callee b) q Owner Lower Found Dest) as [[Bound Read] _].
  change (function_lower w n = Some obj) in Lower. fold n in Pin. rewrite Pin in Lower. injection Lower as <-.
  destruct (Read _ _ Mem) as (_ & _ & Acc & Word).
  exists j. split; [exact Owner|]. exists j,q. split.
  { change (match (if accessible S64 (effective_address (mkAddress RSI 8) u) u then
      FunctionImage.lookup files locate i (word_at u (effective_address (mkAddress RSI 8) u)) else None) with
      | Some (a,z) => if Fin.eq_dec i a then None else Some (a,z) | None => None end = Some (j,q)).
    unfold effective_address. cbn [address_base address_displacement].
    rewrite wrap_small by (pose proof (get_reg_range S64 RSI u); lia).
    unfold FunctionImage.lookup. fold A. fold files A in Miss,Located. rewrite Acc,Word,Miss,Located.
    destruct (Fin.eq_dec i j); [exact (False_rect _ (proj1 Get e))|reflexivity]. }
  split; [exact Push|]. split.
  - split; [left; right; right; split; [reflexivity|exists n,b; auto]|].
    split; [intros name Bad; discriminate|exact (fun _ => Unique)].
  - exact (Offer j q r Get Def Route Unique).
Qed.

(** A fixed caller can use the packet offer with its full history. *)
Theorem event (Named : JointFamilies.Named (extra:=extra) raw locate units relocate V providers start first) c l u b xs F thread childD :
  SelectRuntime.ready w (program A) c ->
  JointInvariant.cut (extra:=extra) raw V providers i D BufferedOrigin.ordinary c l site xs ->
  SelectLibrary.generic_ask w (program A) (addr A) (table A) c site b xs (lc_mem l) p u F thread childD ->
  pushable files i p u -> sent c l u b xs F childD.
Proof.
  intros Ready Cut Ask Push.
  apply (proj2 (BufferedOrigin.generic_ask_fixed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (BufferedEvent.fixed _ _ _ Ready))) in Ask.
  refine (transmit _ _ _ _ _ _ _ _ Ask Push _).
  intros j q r. exact (Named i D c _ j q r l site b xs p u F thread childD Cut Ask).
Qed.

(** An adapter records the remaining space instead of the allocation
    history. It uses the same destination and return address. *)
Theorem adapter library provide marks
    (G : JointFamilies.Gates (extra:=extra) arms raw locate units relocate V providers library provide marks start first)
    (Return : JointFamilies.PReturn (extra:=extra) raw locate units relocate V providers start first)
    (Pop : JointFamilies.Pop (extra:=extra) raw V providers) c l u b xs F thread childD :
  CallerCut.cut (extra:=extra) raw V providers i D BufferedOrigin.ordinary c l site xs ->
  BufferedOrigin.generic_ask w (program A) (addr A) (table A) c BufferedOrigin.ordinary site b xs (lc_mem l) p u F thread childD ->
  pushable files i p u -> sent c l u b xs F childD.
Proof.
  intros Cut Ask Push. refine (transmit _ _ _ _ _ _ _ _ Ask Push _).
  intros j q r. exact (PacketNamed.offer (extra:=extra) raw locate units relocate V providers library provide marks start first
    G Return Pop i D c _ j q r l site b xs p u F thread childD Cut Ask).
Qed.
End Send.
End PrivateRoots.
