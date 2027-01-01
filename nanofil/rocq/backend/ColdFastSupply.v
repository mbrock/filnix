(** A [[thunk]] and a redirected call use the same fast library service.
    The plan identifies that service. The supplier must preserve hidden
    atomic entries in the memory that accompanies the machine result. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Amd64Machine Amd64Flow Amd64File Gimso SelectTerms
  SelectRuntime SelectImport SelectCrossEdge ImageViews SelectDriver.
From Backend Require BufferedOrigin ColdAdapterCases ColdAtomic ColdBuffered ColdFixedExternal ColdReply ColdRequest
  DeliveryDesign DirectGrants DirectManifest Frozen ImageEnvironment ImageRedirect
  Joint JointInvariant LibraryChoice LibraryOffer LinkedRequests LinkedStack MissEntry NextChoice
  ColdProduce OpenIR ProviderReply Redirect RemoteListing SelectContext SelectSignatures.

Section File.
Context {count : nat} {extra : list Values.ptr}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable marks : id -> bool.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let request := LinkedRequests.request raw units V providers locate relocate library marks.

Section Caller.
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Variable how : BufferedOrigin.binding.
Let A := files i.
Let w := active_world V i D.
Let service := LinkedRequests.contract (extra:=extra) raw V providers library i D c how.

(** A redirect can only win after the loader has checked the extra
    binding. This rules out the vacuous branch of the redirect grant. *)
Lemma selected x kind site : kind = Joint.thunk \/ kind = Joint.redirect ->
  SelectSignatures.grant (extra:=extra) raw locate units relocate V providers library marks i D c how x kind site ->
  request i x = Some (LinkedRequests.Fast (site_name site)) /\ service (LinkedRequests.Fast (site_name site)).
Proof.
  intros Kind (Route & Grant & sig & Req).
  pose proof (proj1 (LinkedRequests.item (extra:=extra) raw units V providers locate relocate library marks i D c how x) Grant) as Supply.
  assert (Used : request i x = Some (LinkedRequests.Fast (site_name site))).
  { unfold request,LinkedRequests.request. rewrite Route. destruct Kind as [-> | ->]; rewrite Req; [reflexivity|].
    unfold Joint.choose_route in Route. cbn zeta in Route. rewrite Req in Route.
    unfold Redirect.extra in Route. rewrite Req in Route.
    destruct (Redirect.additional _ _ _ _ _ _ _ _ _ _ _) eqn:More; [reflexivity|].
    repeat match type of Route with
    | context [if ?a then _ else _] => destruct a; try discriminate
    | context [match ?a with _ => _ end] => destruct a; try discriminate
    end. }
  split; [exact Used|]. unfold request in Used. now rewrite Used in Supply.
Qed.

(** The ordinary contract covers stops. On success a provider only needs
    one framed witness, even if other logical memories describe the
    same machine. The provider does not need to inspect the plan. *)
Definition success n (post : call_site -> list word -> mem -> SelectContext.context ->
    footprint -> function_call -> Z -> machine -> machine -> Prop) := forall site b xs m k u F thread d v,
  let inner := invoke b xs m u k in
  DeliveryDesign.entry w (addr A) (env A) (LibraryChoice.named library i n) (program A) c how site b xs m k u F ->
  registered_at w thread inner F d -> call_helper (rt A) (symbol_name b) u = Some v ->
  post site xs m F d inner k u v.

Definition framed n := success n (fun site xs m F d inner k _ v =>
  ColdReply.receive (extra:=extra) w (env A) site xs m F d inner k v).

(** If every ordinary reply preserves the atomic map, the existing
    service contract supplies everything else. *)
Definition preserves n := success n (fun site xs m F d inner k _ v =>
  forall o t, LibraryOffer.delivery F (rebind w d) inner k v o t ->
  OpenIR.E_roots extra (env A) site xs m o t -> ColdAtomic.frame extra (env A) xs m t).

Lemma ordinary n : preserves n -> service (LinkedRequests.Fast n) -> framed n.
Proof.
  intros Frame Serve site b xs m k u F thread d v inner Entry Reg Go.
  specialize (Serve site b xs m k u F thread d Entry Reg).
  change (DeliveryDesign.answer (extra:=extra) (rt A) w (env A) site xs m F d inner k u (symbol_name b)) in Serve.
  unfold DeliveryDesign.answer in Serve. rewrite Go in Serve.
  destruct Serve as (o & t & Delivery & Safe). exists o,t.
  exact (conj Delivery (conj Safe (Frame site b xs m k u F thread d v Entry Reg Go o t Delivery Safe))).
Qed.

(** A provider that still has the store step can instead exhibit just
    its own reply. The step and the delivery use the same output heap. *)
Lemma helper n : success n (fun site xs m F d inner k u v =>
  exists o t J ro, LibraryOffer.delivery F (rebind w d) inner k v o t /\
    ProviderReply.helper (SelectContext.outer F) J ro m u t v /\ OpenIR.E_roots extra (env A) site xs m o t) ->
  framed n.
Proof.
  intros Run site b xs m k u F thread d v inner Entry Reg Go.
  destruct (Run site b xs m k u F thread d v Entry Reg Go) as (o & t & J & ro & Delivery & Step & Safe).
  exists o,t. exact (conj Delivery (proj1 (ColdProduce.helper extra _ _ _ _ _ _ _ _ _ _ _ Step Safe))).
Qed.

Theorem reply x kind : kind = Joint.thunk \/ kind = Joint.redirect ->
  (forall n, request i x = Some (LinkedRequests.Fast n) -> service (LinkedRequests.Fast n) -> framed n) ->
  ColdReply.reply (extra:=extra) raw locate units relocate V providers library marks i D c how kind x.
Proof.
  intros Kind Frame site b xs m k u F thread d v inner Grant Entry Reg Go.
  destruct (selected x kind site Kind Grant) as [Used Serve].
  exact (Frame _ Used Serve site b xs m k u F thread d v Entry Reg Go).
Qed.
End Caller.

Variable start : id.
Variable first : function_call.

(** The provider sees the same stack bound, physical caller and argument
    sources as in the ordinary supply contract. The caller proves that
    the fast name occurs in the file's service list. *)
Definition supply i D c how := LinkedStack.within V start first D -> DirectGrants.frame first (call_machine c) ->
  BufferedOrigin.source (active_world V i D) (program (files i)) c how ->
  forall n, In (LinkedRequests.Fast n) (LinkedRequests.required raw units V providers locate relocate library marks i) ->
  LinkedRequests.contract (extra:=extra) raw V providers library i D c how (LinkedRequests.Fast n) ->
  framed i D c how n.

Theorem item {loader} i D c how x kind : supply i D c how ->
  JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first i D c how ->
  In x (items (program (files i))) -> kind = Joint.thunk \/ kind = Joint.redirect ->
  ColdReply.reply (extra:=extra) raw locate units relocate V providers library marks i D c how kind x.
Proof.
  intros Supply (Called & _ & [Source _] & _ & _ & _ & Frame & _) Member Kind.
  apply reply; [exact Kind|]. intros n Used.
  apply (Supply (LinkedStack.reached_with (extra:=extra) (loader:=loader) raw units V providers locate relocate start first i D c how Called) Frame Source).
  apply nodup_In,in_flat_map. exists x. split; [exact Member|]. unfold request in Used. rewrite Used. now left.
Qed.

(** A converted caller uses a packet binding. Its listing supplies the
    item, and the grant inside the reply identifies the chosen thunk. *)
Theorem nested {loader} :
  (forall i D c ys, supply i D c (BufferedOrigin.packet ys (call_arguments c))) ->
  RemoteListing.replies (extra:=extra) (loader:=loader) raw locate units relocate V providers library marks start first.
Proof.
  intros Supply i D c ys incoming K flags words ctx how Entry _ x Member _.
  exact (item i D c how x Joint.thunk (Supply i D c ys) Entry Member (or_introl eq_refl)).
Qed.

Variable T : ImageEnvironment.table.
Variable data : list Frozen.object.
Variable hs : list Frozen.handle.
Variable storage : Frozen.store.
Variable frames : list Frozen.frame.
Variable gs : list Frozen.global.
Theorem fixed : (forall i D c, supply i D c BufferedOrigin.ordinary) ->
  ColdFixedExternal.replies (extra:=extra) raw locate units relocate V providers library marks start first T data hs storage frames gs.
Proof.
  intros Supply i D c Entry x Member kind Kind _.
  exact (item i D c BufferedOrigin.ordinary x kind (Supply i D c) Entry Member Kind).
Qed.

(** An adapter still uses the ordinary binding. A buffered caller keeps
    the binding from its entry. Both can use a thunk or a redirect. *)
Theorem adapter : (forall i D c, supply i D c BufferedOrigin.ordinary) ->
  ColdAdapterCases.replies (extra:=extra) raw locate units relocate V providers library marks start first T data hs storage frames gs.
Proof.
  intros Supply i D c Entry _ kind Kind x Member _.
  exact (item i D c BufferedOrigin.ordinary x kind (Supply i D c) Entry Member Kind).
Qed.

Theorem buffered : (forall i D c how, supply i D c how) ->
  ColdBuffered.replies (extra:=extra) raw locate units relocate V providers library marks start first T data hs storage frames gs.
Proof.
  intros Supply i D c how Entry _ kind Kind x Member _.
  exact (item i D c how x kind (Supply i D c how) Entry Member Kind).
Qed.

(** The law above also covers callers that the program never reaches and
    call sites that no instruction makes. The safety proof needs less.
    An ordinary or buffered caller can use a [[thunk]] or a redirect. A
    converted caller can only use a thunk, and only if startup also
    checked the calls in its body. *)
Definition asks (nested : bool) i D c how kind :=
  ((how = BufferedOrigin.ordinary \/ BufferedOrigin.fixed_buffer c = true) /\ (kind = Joint.thunk \/ kind = Joint.redirect)) \/
  (nested = true /\ kind = Joint.thunk /\ exists ys incoming K flags words ctx,
    how = BufferedOrigin.packet ys (call_arguments c) /\
    MissEntry.entry (active_world V i D) (program (files i)) c K flags incoming ys words ctx).

(** A reply is due only after the linked run has entered the caller and
    only for an instruction in that caller's file. The reply itself
    fixes the chosen route, the name and the arguments of the call. *)
Definition demands nested := forall i D c how,
  JointInvariant.entry_with (extra:=extra) (loader:=Some (ColdRequest.Snapshot T data hs storage frames gs))
    raw locate units relocate V providers start first i D c how ->
  forall x, In x (items (program (files i))) -> forall kind, asks nested i D c how kind ->
  ColdReply.reply (extra:=extra) raw locate units relocate V providers library marks i D c how kind x.

(** The single demand says what the four separate demands said. Joining
    them asks nothing new of the runtime and drops nothing. *)
Theorem exact nested : demands nested <->
  ColdFixedExternal.replies (extra:=extra) raw locate units relocate V providers library marks start first T data hs storage frames gs /\
  ColdAdapterCases.replies (extra:=extra) raw locate units relocate V providers library marks start first T data hs storage frames gs /\
  ColdBuffered.replies (extra:=extra) raw locate units relocate V providers library marks start first T data hs storage frames gs /\
  (nested = true -> RemoteListing.replies (extra:=extra) (loader:=Some (ColdRequest.Snapshot T data hs storage frames gs))
    raw locate units relocate V providers library marks start first).
Proof.
  split.
  - intro Demand. split; [|split; [|split]].
    + intros i D c Entry x Member kind Kind _. exact (Demand i D c _ Entry x Member kind (or_introl (conj (or_introl eq_refl) Kind))).
    + intros i D c Entry _ kind Kind x Member _. exact (Demand i D c _ Entry x Member kind (or_introl (conj (or_introl eq_refl) Kind))).
    + intros i D c how Entry Fixed kind Kind x Member _. exact (Demand i D c how Entry x Member kind (or_introl (conj (or_intror Fixed) Kind))).
    + intros On i D c ys incoming K flags words ctx how Entry Miss x Member _.
      refine (Demand i D c how Entry x Member Joint.thunk (or_intror (conj On (conj eq_refl _)))).
      exists ys,incoming,K,flags,words,ctx. exact (conj eq_refl Miss).
  - intros (Fixed & _ & Buffered & Nested) i D c how Entry x Member kind
      [[[-> | Buffer] Kind]|(On & -> & ys & incoming & K & flags & words & ctx & -> & Miss)]
      site b xs m k u F thread d v inner Grant.
    + exact (Fixed i D c Entry x Member kind Kind (proj1 Grant) site b xs m k u F thread d v Grant).
    + exact (Buffered i D c how Entry Buffer kind Kind x Member (proj1 Grant) site b xs m k u F thread d v Grant).
    + exact (Nested On i D c ys incoming K flags words ctx Entry Miss x Member (proj1 Grant) site b xs m k u F thread d v Grant).
Qed.

(** A provider that can prove the wider law need not look at the plan. *)
Theorem enough nested : (forall i D c how, supply i D c how) -> demands nested.
Proof.
  intros Supply i D c how Entry x Member kind Ask. apply (item i D c how x kind (Supply i D c how) Entry Member).
  destruct Ask as [[_ Kind]|(_ & -> & _)]; [exact Kind|now left].
Qed.
End File.
