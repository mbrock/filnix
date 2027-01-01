(** A [[getter]] can return before the caller sends a packet to another
    file. The call history must still identify the sender and its stack
    mapping. We recover those facts for each binding and use the
    instruction at the crossing to check every possible child. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics Steps ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRep SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews ImageExtended FileCuts.
From Backend Require DirectManifest NextChoice BufferedOrigin BufferedEvent NativeEntry Joint LibraryOffer
  LinkedRows PointerRuntime SelectReturn DirectEntry DirectGrants Ownership PointerPlan
  JointFamilies JointInvariant JointReceipt JointPacketReceipt ReturnRows GetterVisit
  Push SendCut FixedActivation PointerBinding LocalExclude SharedExit BufferEntry
  BufferedChildDirect BufferedChildren DirectChild PacketStep PointerChild FastEvent HitCursor HitMachine Hit HitReturn
  SelectReservation SelectIndirectWords SelectFileExit ExitHistory ViewTransport ImageSeparation
  GenericMiss Refusal ConvertedLeave IndexedReport ColdOverlap ColdCrossing ColdRequest ImageEnvironment Frozen LinkedStack RemoteVariadic RemoteFixedSite
  RemoteFixedRow PacketRoot LinkedIR SenderHistory BackingCarry RemoteActivation RemoteHistory FromMiss MissEntry
  PointerPacket Eligible.
From Backend Require ColdPolicy ColdLinked StackWindow RemoteMiss RemoteShort PointerVisit ColdConvertedRows.
From Backend Require ColdHistory ColdChosen ColdEntryHistory.
From Backend Require Import SelectIndirectLink.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Image.
Context {extra : list Values.ptr} {count:nat} {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable plain : id -> name -> bool.
Variable marks : id -> bool.
Variable start : id.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let ptr := JointFamilies.ptr arms.
Let shared := SharedExit.at_label (extra:=extra) raw V providers.
Variable T : ImageEnvironment.table.
Variable data : list Frozen.object.
Variable hs : list Frozen.handle.
Variable storage : Frozen.store.
Variable frames : list Frozen.frame.
Variable gs : list Frozen.global.
Let loader := Some (ColdRequest.Snapshot T data hs storage frames gs).
Let entry := JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first.
Let why := explains_with (extra:=extra) (loader:=loader) files locate units relocate V L start first.
Let called := NativeEntry.called_at_with (loader:=loader) (extra:=extra) files locate units relocate V L start first.

(** ## What a caller owes its children

    JointFamilies.v states the rule for a named call and the rule for a named
    packet. PointerChild.v states the rule for a pointer call whose tag
    matches, which enters the fast body. A pointer call whose tag does not
    match enters the public adapter of a fixed function, and we state that
    rule here. Each rule gives the child's entry facts and says nothing about
    its return. *)
Definition FastRow := PointerChild.FastRow_with (loader:=loader) (extra:=extra) raw locate units relocate V providers start first.
Definition MissRow i D c how := forall p u j q d child bound receive,
  PointerRuntime.reached_with (loader:=loader) (extra:=extra) raw locate units relocate V providers start first -> entry i D c how ->
  GenericMiss.miss_roots files locate relocate V L extra i p u j q D c how d child bound receive ->
  child_account files V L first extra j child bound -> BufferedOrigin.fixed_buffer child = true ->
  called j d child bound -> entry j d child bound.
Definition enters i D c how :=
  JointFamilies.DirectRow_with (loader:=loader) (extra:=extra) raw locate units relocate V providers start first i D c how /\
  JointFamilies.PacketRow_with (loader:=loader) (extra:=extra) raw locate units relocate V providers start first i D c how /\
  FastRow i D c how /\ MissRow i D c how.

Hypothesis Named : SendCut.named_with (loader:=loader) (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks start first.
Hypothesis Local : PointerPlan.named_only (JointFamilies.local arms).
Variable read : Z -> option Z.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let inv := ColdCrossing.inv (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs ptr Linked Services.
Let guarded := ColdCrossing.guarded (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs ptr Linked Services.

(** A variadic adapter can enter a body that makes another call. The
    destination proof must start that body with the caller's real packet
    and the tables that the history supplies at the child's entry. *)
Definition nonfixed := forall log rest i p u j q v D c how d child bound receive,
  PointerRuntime.reached_with (loader:=loader) (extra:=extra) raw locate units relocate V providers start first ->
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  why log rest i i D c how -> inv rest i i D c how p u -> entry i D c how ->
  GenericMiss.miss_roots files locate relocate V L extra i p u j q D c how d child bound receive ->
  child_account files V L first extra j child bound -> BufferedOrigin.fixed_buffer child = false ->
  guarded ((Suspend i (S p) D c receive,how)::rest) j j d child bound q v.

(** The combined scan checks simple variadic bodies at the call site.
    The other scan checks only fixed destinations there. It obtains
    eligibility from the sender's listing and handles nested calls in
    the destination's own listing. *)
Definition routes :=
  (forall i, RemoteFixedSite.combined raw locate V providers read ptr i = true /\ RemoteVariadic.stable V read i) \/
  (forall i, RemoteFixedSite.check raw locate V providers read ptr i = true /\ RemoteVariadic.stable V read i) /\
  (forall i D c how k p u q B b prev recv, PacketRoot.adapter c = true ->
    GenericMiss.miss_roots files locate relocate V L extra k p u i q B b prev D c how recv ->
    Eligible.eligible (program (files i)) (call_function c) = true) /\ nonfixed.
Hypothesis Scan : routes.

(** A mismatched tag enters the adapter of a fixed function. The image check
    compares the adapter's word with the code it must enter, so we need from
    the caller only the stack and the lock laws that it lends. *)
Lemma crossed_by both i D c how : RemoteFixedSite.scan raw locate V providers read both ptr i = true ->
  RemoteVariadic.stable V read i -> (entry i D c how -> PointerPacket.sends raw V providers i D c how) -> MissRow i D c how.
Proof.
  intros Rows Stable Lends p u j q d child bound receive Child Entry Event Account Fixed Called.
  pose proof Named as (Good & _ & _ & _ & Laws & _ & Check & [Pass _] & _).
  refine (PointerPacket.activate_with (loader:=loader) (extra:=extra) raw locate units relocate V providers start first Good Laws Check Child
    i p u j q D c how d child bound receive Entry (Lends Entry) Event Account Fixed _ Called).
  intros a s cfg F ys words Ask Conv Plain Eq. rewrite Eq.
  exact (RemoteFixedRow.destination raw locate relocate V providers read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Stable Ask Conv Plain
    (proj1 (RemoteFixedSite.chosen raw locate units relocate V providers read library provide marks arms Local Pass both
      _ _ _ _ _ _ _ _ _ _ _ _ _ Rows Stable Ask))).
Qed.

Lemma crossed i D c how : (entry i D c how -> PointerPacket.sends raw V providers i D c how) -> MissRow i D c how.
Proof.
  destruct Scan as [Both|[Fixed _]].
  - exact (crossed_by true i D c how (proj1 (Both i)) (proj2 (Both i))).
  - exact (crossed_by false i D c how (proj1 (Fixed i)) (proj2 (Fixed i))).
Qed.

(** Every binding except a converted packet satisfies the four rules. The
    existing proofs need the binding of this caller only, so the history of
    other callers does not matter. *)
Theorem standard i D c how : PointerBinding.valid c how -> enters i D c how.
Proof.
  intro Valid. pose proof Named as (Good & Place & _ & _ & Laws & Offers & Check & Pass & _ & Load & Runtime & _).
  assert (Both : JointFamilies.DirectRow_with (loader:=loader) (extra:=extra) raw locate units relocate V providers start first i D c how /\
    JointFamilies.PacketRow_with (loader:=loader) (extra:=extra) raw locate units relocate V providers start first i D c how).
  { destruct (BufferedOrigin.fixed_buffer c) eqn:Fixed.
    - split.
      + exact (BufferedChildDirect.direct_with (loader:=loader) (extra:=extra) raw locate units relocate V providers start first Good Place Laws Check Runtime i D c how Fixed).
      + exact (BufferedChildren.push_with (loader:=loader) (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first
          Pass Offers Good Load Laws Check Runtime i D c how Fixed).
    - rewrite (Valid Fixed). split.
      + exact (DirectChild.ordinary_with (loader:=loader) (extra:=extra) raw locate units relocate V providers start first Good Place Laws Check Runtime i D c Fixed).
      + exact (PacketStep.ordinary_with (loader:=loader) (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first Named i D c Fixed). }
  split; [exact (proj1 Both)|]. split; [exact (proj2 Both)|]. split.
  - intros p u j q site b xs ys m F thread d A B w k child Child Entry Room Ne Unique Floor Ask Account Reached.
    destruct (PointerChild.fast_with (loader:=loader) (extra:=extra) raw locate units relocate V providers start first Good Laws Check Child
      i D c how p u j q site b xs ys m F thread d Entry
      (PointerChild.sender_with (loader:=loader) raw locate units relocate V providers start first i D c how Valid Entry)
      Room Ne Unique Floor Ask Account Reached) as (Pc & Here & _ & Next).
    exact (conj Pc (conj Here Next)).
  - apply crossed. intro Entry. left.
    exact (PointerChild.sender_with (loader:=loader) raw locate units relocate V providers start first i D c how Valid Entry).
Qed.

(** ## A caller that received a converted packet

    The record of this caller holds two argument lists and no more. Its stack
    bounds and its arguments come from the call that sent the packet, and that
    call may lie behind other calls that have returned since. We find the call
    in the history and start the adapter from it again. *)
Hypothesis Initial : FixedActivation.admission (at_file V start) (files start) first.
Lemma received_by i D c how : entry i D c how ->
  (forall k p u q B b prev recv, PacketRoot.adapter c = true ->
    GenericMiss.miss_roots files locate relocate V L extra k p u i q B b prev D c how recv ->
    Eligible.eligible (program (files i)) (call_function c) = true) ->
  PointerBinding.valid c how \/
  PacketRoot.adapter c = true /\ exists K ro site ys words rc, how = BufferedOrigin.packet ys (call_arguments c) /\
    MissEntry.entry (active_world V i D) (program (files i)) c K ro site ys words rc.
Proof.
  intros ((log & rest & q0 & _ & _ & Why) & _) Eligible. pose proof Named as (Good & _ & _ & _ & Laws & _ & Check & _).
  destruct (proj1 (RemoteHistory.history_with (loader:=loader) (extra:=extra) raw locate units relocate V providers start first _ _ _ _ _ _ _ Why) eq_refl)
    as [->|(k & p & u & q & B & b & prev & recv & tail & ys & xs & -> & Bound & Event & Account & Kind)]; [left; now intro|].
  destruct Kind as [[On _]|[Adapter Args]]; [left; intro Off; congruence|].
  right. split; [exact Adapter|].
  pose proof (proj2 (BackingCarry.carried_with (loader:=loader) files V _ _ _ _ _ _ _ _ _ _ _ _ _
    (RemoteActivation.initial raw V providers start first Initial) Why)) as Backs.
  pose proof (proj2 (SenderHistory.carried_with (loader:=loader) files V first _ _ _ _ _ _ _ _ _ _ _ _ Why)) as Anchors.
  apply Forall_inv in Backs,Anchors. cbn [fst parent] in Backs,Anchors.
  pose proof Event as (a & s & cfg & F & zs & words & fr & Ask & _ & Eq & _).
  assert (Same : call_function c = call_function a) by now rewrite Eq.
  pose proof (Eligible _ _ _ _ _ _ _ _ Adapter Event) as Test.
  assert (Member : In (IFunc (call_function c)) (program (files i))).
  { pose proof Ask as (_ & _ & _ & _ & _ & ? & f & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Found & _ & _ & _ & _ & Raw & _).
    rewrite Same,Raw. cbn [call_function]. pose proof (find_fn_in _ _ _ Found) as M.
    now rewrite (proj1 (environment_base _ _ _ (proj2 (proj2 (proj2 (Good i)))))) in M. }
  pose proof (proj1 (andb_true_iff _ _) (proj1 (forallb_forall _ _) Check i (Ownership.full _ i))) as [Inventory _].
  apply child_facts in Account as [Account _].
  destruct (FromMiss.from_miss files locate relocate V L k p u i q B b prev D c how recv first (Good i) Inventory (Anchors k B) Backs
    (requirements files V i D c (Laws i) Member (proj1 (proj1 Account))) Test Event)
    as (_ & _ & site & G & vs & ws & pl & rc & Eq' & _ & _ & Entry & _).
  do 6 eexists. split; [exact Eq'|exact Entry].
Qed.

Lemma received i D c how : entry i D c how -> PointerBinding.valid c how \/
  PacketRoot.adapter c = true /\ exists K ro site ys words rc, how = BufferedOrigin.packet ys (call_arguments c) /\
    MissEntry.entry (active_world V i D) (program (files i)) c K ro site ys words rc.
Proof.
  intro Entry. apply (received_by i D c how Entry).
  destruct Scan as [Both|(_ & Eligible & _)]; [|exact (Eligible i D c how)].
  intros k p u q B b prev recv Adapter (a & s & cfg & F & zs & words & fr & Ask & _ & Eq & _).
  pose proof Named as (_ & _ & _ & _ & _ & _ & _ & [Pass _] & _). destruct (Both k) as [Rows Stable].
  destruct (RemoteFixedSite.chosen raw locate units relocate V providers read library provide marks arms Local Pass true
    _ _ _ _ _ _ _ _ _ _ _ _ _ Rows Stable Ask) as [_ Body].
  assert (Same : call_function c = call_function a) by now rewrite Eq. rewrite <- Same in Body.
  exact (proj1 (Body eq_refl (proj1 (proj1 (andb_true_iff _ _) Adapter)))).
Qed.

(** The adapter's entry lends the same stack as any other buffered entry. The
    four rules therefore hold for the second kind of caller as well. *)
Theorem converted i D c how : entry i D c how -> enters i D c how.
Proof.
  intro Here. destruct (received i D c how Here) as [Valid|(Adapter & K & ro & site & ys & words & rc & -> & Miss)]; [exact (standard i D c how Valid)|].
  pose proof Named as (Good & Place & _ & _ & Laws & Offers & Check & Pass & _ & Load & Runtime & _).
  split; [|split; [|split]].
  - exact (BufferedChildDirect.converted_with (loader:=loader) (extra:=extra) raw locate units relocate V providers start first Good Place Laws Runtime
      i D c K ro site ys words rc (fun j _ _ _ _ _ => proj1 (forallb_forall _ _) Check j (Ownership.full _ j)) Initial Adapter Miss).
  - exact (BufferedChildren.converted_with (loader:=loader) (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first
      Pass Offers Good Load Laws Check Runtime i D c K ro site ys words rc Initial Adapter Miss).
  - exact (PointerChild.converted_with (loader:=loader) (extra:=extra) raw locate units relocate V providers start first Good Laws Check
      i D c K ro site ys words rc Initial Adapter Miss).
  - apply crossed. intros (_ & _ & _ & _ & _ & _ & Frame & _). right.
    exact (BufferedChildDirect.converted_access raw V providers start first i D c K ro site ys words rc Initial Adapter Miss Frame).
Qed.
Let sent := ColdCrossing.sent (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs ptr Linked Services.
Let arrive := ColdCrossing.arrive (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs.
Hypothesis Body : ColdCrossing.select (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs ptr Linked Services.
Let begin rest i p j q D c how receive d child bound := ColdCrossing.begin (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs ptr Linked Services rest i p j q D c how receive d child bound Body.
Hypothesis Stack : LinkedStack.on_stack raw V providers start first.
(** A getter runs on behalf of the caller. It starts no source function, so
    the proof of the visit does not look at the caller's binding. *)
Lemma getter log rest i p u j q v D c how n x receive :
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v -> inv rest i i D c how p u ->
  nth_error (code (files i)) p = Some x -> getter_route files locate i j q n ->
  helper_form x = ins0 "call" [plt (getter_symbol (name_text n))] ->
  ReturnRows.requested raw V providers i D c how j n x u receive ->
  guarded ((Suspend i (S p) D c receive,how)::rest) j i D c how q v.
Proof.
  intros Cross Inv At Route Form Ask _. destruct Named as (Good & _).
  destruct (sent _ _ _ _ _ _ _ _ _ _ _ Cross Inv) as (Entry & Prefix & Room & Address & y & At' & Away & (_ & Get & _)).
  pose proof (eq_trans (eq_sym At) At') as SameLine. injection SameLine as <-.
  assert (Run : JointInvariant.visit (extra:=extra) raw locate relocate V providers first
    ((Suspend i (S p) D c receive,how)::rest) j i D c how q v).
  { destruct (Get n Form) as [Physical|[accept Cut]].
    - exact (GetterVisit.visit_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first
        i D c how log rest j q p x u n receive v (Good i) (Good j) Entry Prefix Cross At Away Room Physical Route Form Ask).
    - rewrite Address. exact (ColdOverlap.warm (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs
        i j D c how rest p q x u n receive accept (Good i) (Good j) Stack Entry Cut Route Form Ask). }
  destruct Run as (state & Now & Visit).
  right. split; [exact (proj1 Route)|]. exists state. split; [exact Now|]. intros r t Here.
  destruct (Visit r t Here) as [Observe Steps]. split; [|exact Steps]. intro Full.
  destruct (Observe Full) as (Rec & Prog & Out & Back & Access).
  split; [exact Rec|]. split; [exact Prog|]. split; [exact Out|]. split; [|exact Access].
  intros o s args h k z y Here' Move Space. destruct (Back o s args h k z y Here' Move Space) as (frame & prev & tail & Eq & Own & Resume & Accept & _).
  exists frame,prev,tail. do 4 (split; [assumption|]). intro Same. exact (False_rect _ (proj1 Route Same)).
Qed.

(** ## Named calls

    A named call enters an ordinary function in another file. The caller can
    hold its own arguments in registers or in a packet. Both kinds of caller
    reach the same child with the same receipt. *)
Lemma direct log rest i p u j q v D c how site b xs m F thread d name :
  let A := files i in let B := files j in let w := active_world V i D in
  let k := address_of (addr A) (S p) in let child := invoke b xs m u k in
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  why log rest i i D c how -> inv rest i i D c how p u -> enters i D c how ->
  overrides files units i name j q -> direct_route L A B site b q ->
  (direct_ask w A c site b xs m p u F thread d name \/
    (BufferedOrigin.buffered c = true /\ BufferedOrigin.direct_ask w A c how site b xs m p u F thread d name)) ->
  child_account files V L first extra j child BufferedOrigin.ordinary ->
  guarded ((Suspend i (S p) D c (receives_roots L extra A B w d F child k site xs m),how)::rest) j j d child BufferedOrigin.ordinary q v.
Proof.
  intros A B w k child Cross Why Inv (Direct & _) Over Route Ask Account. pose proof Named as (_ & _ & Envs & _).
  destruct (sent _ _ _ _ _ _ _ _ _ _ _ Cross Inv) as (Entry & _ & Room & -> & _).
  assert (Called : called j d child BufferedOrigin.ordinary).
  { refine (arrive log rest i p u j q _ D c how (receives_roots L extra A B w d F child k site xs m) d child _ Cross eq_refl (proj2 (proj2 Route)) _). destruct Ask as [Ord|[Buf Ask]].
    - eapply ImageExtended.override_call; eassumption.
    - eapply ImageExtended.buffered_call; [exact Why| |exact Account]. eapply BufferedEvent.public; eassumption. }
  destruct (Direct p u j q site b xs m F thread d name Entry Room Over Route Ask Account Called) as (Pc & Here & Child).
  refine (begin rest i p j q D c how _ d child _ (fun _ => eq_refl) I Child (proj2 (proj2 Route)) Pc Here _).
  intros y Actual Full.
  destruct (JointReceipt.direct_with (loader:=loader) (extra:=extra) raw locate units relocate V providers start first
    (LinkedIR.E_link_roots extra L) (fun _ _ _ _ _ _ h => h) (LinkedIR.compiled_return_roots extra L)
    i D c how j q p u site b xs m F thread d name y Envs Entry Child Over Route Ask Actual Full) as (_ & o & last & Delivery & Accepted & _).
  exists o,last. exact (conj Delivery Accepted).
Qed.
Lemma packet log rest i p u j q v D c how site b xs m F thread d r :
  let A := files i in let B := files j in let w := active_world V i D in
  let k := address_of (addr A) (S p) in let child := invoke b xs m u k in
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  why log rest i i D c how -> inv rest i i D c how p u -> enters i D c how ->
  BufferedOrigin.generic_ask w (program A) (addr A) (table A) c how site b xs m p u F thread d ->
  getter_route files locate i j r (site_name site) -> defines_packet B site -> generic_route L A B site b q ->
  child_account files V L first extra j child BufferedOrigin.ordinary ->
  guarded ((Suspend i (S p) D c (generic_receives_roots L extra A B w d F child k site xs m),how)::rest) j j d child BufferedOrigin.ordinary q v.
Proof.
  intros A B w k child Cross Why Inv (_ & Packet & _) Ask Get Def Route Account.
  pose proof Named as (Good & _ & Envs & _ & _ & Offers & _ & Pass & _).
  destruct (sent _ _ _ _ _ _ _ _ _ _ _ Cross Inv) as (Entry & _ & Room & _ & x & At & _ & (_ & _ & Single)).
  pose proof Ask as (_ & _ & _ & _ & _ & _ & _ & Line & _).
  assert (Unique : unique_line files locate i (S p)).
  { apply Single. right. pose proof (eq_trans (eq_sym At) Line) as Eq. now injection Eq. }
  destruct (Packet log p u j q v rest site b xs m F thread d r Cross Why Entry Ask Get Def Route Unique Account) as (-> & Pc & _ & Child).
  pose proof (proj2 (proj2 (proj2 (proj2 Route)))) as Label.
  refine (begin rest i p j q D c how _ d child _ (fun _ => eq_refl) I Child Label Pc (proj1 Unique) _).
  intros y Actual Full.
  assert (Event : SelectLibrary.generic_ask w (program A) (addr A) (table A) c site b xs m p u F thread d \/
    (BufferedOrigin.buffered c = true /\ BufferedOrigin.generic_ask w (program A) (addr A) (table A) c how site b xs m p u F thread d)).
  { destruct (BufferedOrigin.buffered c) eqn:Buf; [now right|]. left.
    pose proof (LocalExclude.ordinary _ _ _ _ (proj1 (proj1 (proj2 (proj2 Entry)))) Buf) as Eq. subst how.
    now apply BufferedOrigin.generic_ask_fixed in Ask. }
  destruct (JointPacketReceipt.packet_with (loader:=loader) (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first Good Pass
    (LinkedIR.E_link_roots extra L) (fun _ _ _ _ _ _ h => h) (LinkedIR.compiled_return_roots extra L)
    i D c how j q p u site b xs m F thread d r y Envs Offers Entry Child Get Def Route Event Actual Full) as (_ & o & last & Delivery & Accepted & _).
  exists o,last. exact (conj Delivery Accepted).
Qed.

(** ## Pointer calls

    A matching tag enters the fast body, which returns through the register
    convention. The caller converts the arguments before the call and converts
    the result after it, so the receipt speaks of the caller's own site. *)
Lemma fast log rest i p u j q v D c how : PointerRuntime.reached_with (loader:=loader) (extra:=extra) raw locate units relocate V providers start first ->
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  why log rest i i D c how -> inv rest i i D c how p u -> enters i D c how ->
  unique_line files locate i (S p) -> JointInvariant.checked raw locate V providers i u ->
  Push.fast (extra:=extra) files locate relocate V L first guarded i p u j q v rest D c how.
Proof.
  intros Child Cross Why Inv (_ & _ & Fast & _) Unique Tag d child receive Event Account.
  pose proof Named as (_ & _ & Envs & _).
  destruct (sent _ _ _ _ _ _ _ _ _ _ _ Cross Inv) as (Entry & _ & Room & Eqv & _).
  destruct Event as [i D c how p u j q site b xs ys m F thread d A B w k C Route Ask].
  pose proof Ask as (_ & _ & _ & _ & _ & _ & (_ & _ & Label) & (t & _ & _ & Lower & Obj & Word) & _ & Addr & Conv &
    (_ & _ & _ & [Prov _] & Line & _) & _ & _ & Scalar).
  pose proof Cross as (_ & _ & _ & op & suf & args & h & At & Step).
  unfold A in Line. rewrite Line in At. injection At as <- <- <-.
  destruct (HitMachine.crossing files locate relocate i _ _ _ _ _ _ Step) as (_ & _ & _ & Ne & Where).
  assert (Both : compatible_result (fn_ret (callee b)) (Abi.result_ret (site_result site)) /\
    limit u <= stack u + SelectReservation.reservation (Abi.fast_params (fn_params (callee b)))).
  { destruct Tag as (o & names & ret & args & tag & Agree & Complete & CheckTag & Sig & Value & Enough).
    rewrite Value in Word. subst t. rewrite Addr in Where.
    pose (s := mkCallSite (site_label site) ret (site_name site) args (site_rest site) (site_jump site)).
    destruct (Hit.sound files o V locate i L true names s tag _ j q Agree CheckTag (Complete _ _ Lower) Sig Obj Where Ne)
      as (b' & Tab' & _ & _ & _ & _ & OK).
    pose proof Ask as (_ & _ & _ & _ & Tab & _). change (table A (site_name site) = Some b') in Tab'.
    rewrite Tab in Tab'. injection Tab' as <-. split; [exact (HitCursor.compatible _ _ _ _ (Hit.returns _ _ OK) Scalar Conv)|].
    rewrite (proj1 (SelectIndirectWords.matching_layout _ _ (Hit.words _ _ OK))). exact Enough. }
  destruct Both as [Match Floor]. change (v = call_machine C) in Eqv. subst v.
  assert (Reached : called j d C BufferedOrigin.ordinary).
  { refine (arrive log rest i p u j q _ D c how (FastEvent.fast_receives_roots extra L A B w d F C k site xs m) d C _ Cross eq_refl Label _).
    eapply fast_call; [exact Why|econstructor; [exact Route|exact Ask]|exact Account]. }
  destruct (Fast p u j q site b xs ys m F thread d Child Entry Room Ne Unique Floor Ask Account Reached) as (Pc & Here & Next).
  change (SelectReturn.caller_pc (call_machine C) = k) in Pc.
  refine (begin rest i p j q D c how _ d C _ (fun _ => eq_refl) I Next Label Pc Here _).
  intros y (o & last & Exit) Full.
  destruct Entry as (_ & _ & _ & _ & _ & _ & _ & Space & Within & _).
  destruct (JointReceipt.lender _ _ _ _ _ _ Prov Space) as (_ & Loan & _).
  pose proof Ask as (_ & Name & _ & _ & _ & _ & _ & (sig & Code & Symbol & _) & _).
  assert (Ad : PacketRoot.adapter C = false).
  { unfold PacketRoot.adapter,C. cbn [call_function call_label invoke]. rewrite Symbol,Name.
    apply andb_false_iff. right. apply String.eqb_neq,not_eq_sym,BufferedEvent.symbols. exact (BufferedEvent.positive _ _ _ Code). }
  pose proof (ImageExtended.fixed_child b ys m u k _ _ _ _ Code Symbol) as Buf.
  unfold ImageExtended.agrees in Buf. fold C in Buf. rewrite Ad in Buf.
  unfold shared,SharedExit.at_label in Exit. cbn zeta in Exit.
  unfold BufferedOrigin.fixed_buffer in Exit. rewrite Buf,Ad,Pc in Exit. destruct Exit as (ls & [Result Clean] & Book).
  assert (Moved : SelectFileExit.cleanup_result (LinkedIR.E_link_roots extra L) (rebind w d) (env B) ls C (Returned k) y o last).
  { split; [exact Result|]. intros z Eq. destruct (Clean _ Eq) as (t0 & Delivery & Rest). exists t0.
    exact (conj (ViewTransport.transport V d j i _ _ _ _ _ _ _ Delivery) Rest). }
  destruct (HitReturn.through (extra:=extra) L w A B c how site b xs ys m p u F thread d q y o last ls m Envs Ask Match Loan
    (Within y Full) (ExitHistory.begin _ _ m) (Book k eq_refl) Moved) as (t0 & Given & Accepted & _).
  exists o,t0. now split.
Qed.

(** A mismatched tag enters the public adapter of a fixed function. The child
    receives the converted arguments and the caller reads the result through
    the receipt that it kept for the original packet. *)
Lemma miss log rest i p u j q v D c how d child bound receive : PointerRuntime.reached_with (loader:=loader) (extra:=extra) raw locate units relocate V providers start first ->
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  why log rest i i D c how -> inv rest i i D c how p u -> enters i D c how ->
  GenericMiss.miss_roots files locate relocate V L extra i p u j q D c how d child bound receive ->
  child_account files V L first extra j child bound -> BufferedOrigin.fixed_buffer child = true ->
  guarded ((Suspend i (S p) D c receive,how)::rest) j j d child bound q v.
Proof.
  intros Runtime Cross Why Inv (_ & _ & _ & Miss) Event Account On. pose proof Named as (_ & _ & Envs & _).
  destruct (sent _ _ _ _ _ _ _ _ _ _ _ Cross Inv) as (Entry & _ & _ & -> & _).
  destruct (GenericMiss.grounded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Event) as (Machine & Label & _).
  assert (Reached : why (into i p u j q::log) ((Suspend i (S p) D c receive,how)::rest) j j d child bound) by (eapply missed_call; eassumption).
  pose proof (arrive log rest i p u j q _ D c how receive d child bound Cross (eq_sym Machine) Label Reached) as Called.
  pose proof (Miss p u j q d child bound receive Runtime Entry Event Account On Called) as Child.
  pose proof (threaded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reached) as [Tie _].
  destruct Event as (a & s & cfg & F & ys & words & fr & Ask & Conv & Eq & Bound & Frame & Reply).
  pose proof Ask as (_ & _ & _ & _ & [Here _] & xs & f & label & tag & thread & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    _ & _ & _ & Check & _ & _ & Raw & Cont & _ & [Prov _] & [Ret _] & _).
  fold owner files in Machine |- *. rewrite <- Machine. refine (begin rest i p j q D c how receive d child bound _ Tie Child Label _ Here _).
  - intro Off. congruence.
  - rewrite Eq. exact (eq_trans Ret Cont).
  - intros y (o & pre & Exit) Full.
    assert (K : SelectReturn.caller_pc (call_machine child) = address_of (addr (files i)) (S p)) by (rewrite Eq; exact (eq_trans Ret Cont)).
    destruct Entry as (_ & _ & _ & _ & _ & _ & _ & Space & Within & _).
    unfold shared,SharedExit.at_label in Exit. cbn zeta in Exit. rewrite On,K in Exit.
    destruct (SharedExit.post _ _ _ _ _ _ _ _ Exit) as (t & Result & Ledger).
    destruct Child as (_ & _ & Act & _).
    destruct (FixedActivation.activation _ _ _ _ Act On) as (_ & _ & z & zs & (_ & Fixed & _) & _).
    subst child. change (variadic_func (call_function a) = false) in Fixed.
    rewrite Fixed in Result,Ledger. rewrite Reply. subst a.
    destruct (SharedExit.compiled _ _ _ _ _ _ _ _ s xs words Result Fixed Check Conv) as (delivered & Report).
    destruct (JointReceipt.lender _ _ _ _ _ _ Prov Space) as (_ & Loan & _).
    exists delivered,t. exact (proj1 (ConvertedLeave.leave (extra:=extra) files locate relocate V L i p u j q D c how d _ s cfg F y delivered t (c_mem cfg)
      Ask Envs Loan (Within y Full) (ExitHistory.begin _ _ _) Ledger (IndexedReport.forget _ _ _ _ _ _ _ _ _ _ Report))).
Qed.

(** ## Every explanation of a crossing

    The instruction rules out some explanations immediately. A short
    packet stops at the argument reporter, while a converted packet
    enters the private body of a variadic function. *)
Hypothesis Sites : RemoteMiss.sites raw V providers locate marks read ptr.

(** A short packet stops in the argument reporter. The saved mapping
    survives intervening visits, including a visit to a relocated table. *)
Lemma refused log rest i p u j q v D c how :
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v -> entry i D c how ->
  Push.refused (extra:=extra) files locate relocate V L guarded i p u j q v rest D c how.
Proof.
  intros (_ & _ & _ & op & suf & args & h & Here & Step) Entry receive (d & a & site & cfg & F & Ask & Trap & _) _.
  pose proof (proj1 (proj1 (Refusal.only_short _ _ _ _ _) Trap)) as Short.
  pose proof Named as (Good & _ & _ & _ & _ & _ & _ & [Pass _] & _).
  destruct Entry as ((l & saved & pc & _ & _ & Why) & _ & _ & Honest & _).
  assert (Stable : RemoteVariadic.stable V read i) by (destruct Scan as [Both|[Fixed _]]; [exact (proj2 (Both i))|exact (proj2 (Fixed i))]).
  destruct (RemoteMiss.checked raw V providers locate marks read units relocate library provide ptr
    (JointFamilies.local arms) Local Pass Sites _ _ _ _ _ _ _ _ _ _ _ _ _ Good Stable Honest Ask)
    as (tag & result & Miss & Facts).
  pose proof (RemoteActivation.initial raw V providers start first Initial) as Backing.
  pose proof (RemoteShort.refused files locate relocate j c units V L i p u q D how d a site cfg F tag result
    Linked Services (Good j) (proj1 (BackingCarry.carried_with files V _ _ _ _ _ _ _ _ _ _ _ _ _ Backing Why)) Ask Miss Facts Short) as Path.
  destruct Ask as (Line & _ & Route & _ & _ & xs & f & symbol & sig & thread & Reach & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    _ & _ & _ & _ & _ & _ & Raw & _).
  rewrite Line in Here. injection Here as <- <- <-.
  change (step files locate relocate i p h generic_line u = Some (next j q (Some (into i p u j q)),v)) in Step.
  unfold step in Step. rewrite Route in Step. unfold enter_local in Step. destruct (_ && _)%bool; [|discriminate]. injection Step as <-.
  assert (Ne : i <> j).
  { unfold foreign in Route. destruct (destination _ _ _ _ _ _) as [[k r]|]; [|discriminate]. destruct (Fin.eq_dec i k); [discriminate|]. congruence. }
  right. split; [exact Ne|]. rewrite Raw in Path.
  destruct (PointerVisit.visit (extra:=extra) raw locate relocate V providers first ((Suspend i (S p) D c receive,how)::rest)
    j i D c how q _ cfg Path Reach) as (state & Now & Visit).
  exists state. split; [exact Now|]. intros r t Here. destruct (Visit r t Here) as [Observe Steps]. split; [|exact Steps].
  intro Full. destruct (Observe Full) as (Rec & Prog & Out & Back & Access).
  split; [exact Rec|]. split; [exact Prog|]. split; [exact Out|]. split; [|exact Access].
  intros o s args h0 k z y At Move Space.
  destruct (Back o s args h0 k z y At Move Space) as (frame & prev & tail & Eq & Owner & Resume & Accept & _).
  exists frame,prev,tail. do 4 (split; [assumption|]). intro Bad. contradiction.
Qed.

Hypothesis Grants : DirectGrants.guarded_grants files V first locate relocate.
Hypothesis Supply : Joint.Supply_with (extra:=extra) (loader:=loader) raw units V providers locate relocate library plain marks start first.
Let actual := ColdCrossing.actual (extra:=extra) raw locate relocate V providers.
Let policy i D := ColdChosen.policy (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs i D ptr actual.

Theorem handlers log rest i p u j q v D c how :
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  why log rest i i D c how -> inv rest i i D c how p u -> enters i D c how ->
  Push.handlers (extra:=extra) files locate units relocate V L first guarded i p u j q v rest D c how.
Proof using All.
  intros Cross Why Inv Enter. pose proof Named as (Good & _ & Envs & _ & Laws & _ & Check & [Pass _] & _).
  destruct (sent _ _ _ _ _ _ _ _ _ _ _ Cross Inv) as (Entry & _ & Room & _ & x & At & _ & (Kind & _ & Single)).
  fold owner files in At.
  assert (Gets : Push.getter files locate V guarded i p u j q v rest D c how /\ Push.buffered_getter files locate V guarded i p u j q v rest D c how).
  { split.
    - intros n receive l Route Line Form Ask. eapply getter; [exact Cross|exact Inv|exact Line|exact Route|exact Form|now left].
    - intros n receive Route Line Ask. eapply getter; [exact Cross|exact Inv|exact Line|exact Route|reflexivity|right; now split]. }
  assert (Ordinary : forall w o md, BufferedOrigin.source w md c how -> SelectRuntime.ready o md c -> how = BufferedOrigin.ordinary).
  { intros w o md Src Ready. exact (LocalExclude.ordinary _ _ _ _ Src (BufferedEvent.fixed _ _ _ Ready)). }
  unfold Push.handlers. destruct Kind as [Form|Window].
  - (* named call *)
    assert (Slow : nth_error (code (files i)) p <> Some fast_line).
    { rewrite At. destruct Form as [(s & ->)|[(s & ->)|[-> _]]]; discriminate. }
    split; [|split; [|split; [|split; [exact (proj1 Gets)|split; [|split; [|split; [|split; [|exact (proj2 Gets)]]]]]]]].
    + intros site b xs m F thread d name child Over Ask Route Account.
      exact (direct log rest i p u j q v D c how site b xs m F thread d name Cross Why Inv Enter Over Route (or_introl Ask) Account).
    + intros site b xs m F thread d child [(_ & Line & _) _]. contradiction.
    + intros site b xs m F thread d r child Ask Get Def Route Account.
      pose proof Ask as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Ready & _) & _).
      pose proof (Ordinary _ _ _ (proj1 (proj1 (proj2 (proj2 Entry)))) Ready) as Eq.
      refine (packet log rest i p u j q v D c how site b xs m F thread d r Cross Why Inv Enter _ Get Def Route Account).
      rewrite Eq. apply BufferedOrigin.generic_ask_fixed; [exact (BufferedEvent.fixed _ _ _ Ready)|exact Ask].
    + intros d child receive Event. exfalso. apply Slow.
      exact (proj1 (ImageSeparation.fast_lines (extra:=extra) files locate relocate V L i p u j q D c how d child receive Event)).
    + intros d child bound receive Event. exfalso. exact (LocalExclude.named raw locate relocate V providers i D j q _ p u c how d child bound receive At Form Event).
    + intros receive (d & a & site & cfg & F & (Line & Away & _) & _). exfalso. rewrite At in Line.
      destruct Form as [(s & ->)|[(s & ->)|[_ (n & b & Row & Pin & Fast & Symbol & Label)]]]; try discriminate.
      exact (Away n b Row Pin Fast Symbol Label).
    + intros d child receive Event Account. inversion Event; subst.
      * eapply direct; try eassumption. right; split; eassumption.
      * exfalso. apply Slow. match goal with H : BufferedOrigin.ask _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact (proj1 (proj2 H)) end.
      * eapply packet; eassumption.
  - (* pointer call *)
    pose proof Window as (os & y & off & _ & _ & On & _ & _ & _ & _ & Unique & Kind).
    pose proof (PointerRuntime.on_stack_with (loader:=loader) (extra:=extra) raw locate units relocate V providers start first Stack) as Runtime.
    assert (Line : x = fast_line \/ x = SelectIndirectLink.generic_line) by tauto.
    split; [|split; [|split; [|split; [exact (proj1 Gets)|split; [|split; [|split; [|split; [|exact (proj2 Gets)]]]]]]]].
    + intros s b xs m F t d n child _ (_ & _ & _ & _ & _ & _ & E & _). rewrite At in E. destruct Line as [->| ->]; discriminate.
    + intros s b xs m F t d child [[_ [E [[out Jump] _]]] _]. rewrite At in E.
      destruct Kind as [(_ & _ & Next)|[-> _]]; [exfalso; exact (Next out Jump)|discriminate].
    + intros s b xs m F t d r child (Row & Fast & _ & Pin & _ & _ & _ & E & _) _ _ (_ & _ & _ & Label & Pc).
      destruct Kind as [[-> _]|[_ Away]]; [rewrite At in E; discriminate|exfalso;exact (Away _ _ Row Pin Fast Label Pc)].
    + destruct Kind as [(_ & Tag & _)|[-> _]].
      * exact (fast log rest i p u j q v D c how Runtime Cross Why Inv Enter Unique Tag).
      * intros d child receive Event. destruct (ImageSeparation.fast_lines _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Event) as [E _]. rewrite At in E. discriminate.
    + intros d child bound receive Event Account.
      destruct (BufferedOrigin.fixed_buffer child) eqn:Fixed.
      * exact (miss log rest i p u j q v D c how d child bound receive Runtime Cross Why Inv Enter Event Account Fixed).
      * destruct Scan as [Both|(_ & _ & Nested)].
        2: { exact (Nested log rest i p u j q v D c how d child bound receive Runtime Cross Why Inv Entry Event Account Fixed). }
        destruct (Both i) as [Rows Stable].
        pose proof Event as (a & s & cfg & F & ys & words & fr & Ask & _ & Eq & _).
        assert (Var : variadic_func (call_function child) = true).
        { pose proof Ask as (_ & _ & _ & _ & _ & xs & f & symbol & sig & thread & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
            _ & _ & _ & _ & Label & _ & Raw & _).
          rewrite Eq,Raw in Fixed |- *. cbn [BufferedOrigin.with_arguments call_function]. destruct (variadic_func f) eqn:Var; [reflexivity|].
          unfold BufferedOrigin.fixed_buffer,BufferEntry.buffer,PacketRoot.adapter in Fixed.
          cbn [BufferedOrigin.with_arguments call_function call_label] in Fixed. rewrite Var,Label,String.eqb_refl in Fixed. discriminate. }
        destruct (RemoteFixedSite.chosen raw locate units relocate V providers read library provide marks arms Local Pass true
          _ _ _ _ _ _ _ _ _ _ _ _ _ Rows Stable Ask) as [_ Body0].
        assert (Same : call_function child = call_function a) by now rewrite Eq.
        rewrite <- Same in Body0. destruct (Body0 eq_refl Var) as (Test & Plain & Link & Simple).
        intros _.
        exact (proj1 (ColdConvertedRows.missed_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first Linked Services
          (ColdCrossing.shared (extra:=extra) raw V providers) policy
          library provide marks (JointFamilies.dyn arms) (JointFamilies.local arms) log rest i p u j q v D c how d child bound receive
          Good Laws Check Runtime Initial Envs Pass Grants Supply Cross Why Entry Event Account Test Plain Link Simple)).
    + exact (refused log rest i p u j q v D c how Cross Entry).
    + intros d child receive Out. exfalso. destruct Kind as [(-> & _ & Next)|[-> Away]].
      * eapply ImageSeparation.outgoing_not_fast; eassumption.
      * inversion Out; subst; cbn zeta in *.
        -- match goal with H : BufferedOrigin.direct_ask _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ => destruct H as (_ & _ & _ & _ & _ & _ & E & _) end. discriminate (eq_trans (eq_sym E) At).
        -- match goal with H : BufferedOrigin.ask _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ => destruct H as (_ & E & _) end. discriminate (eq_trans (eq_sym E) At).
        -- match goal with H : BufferedOrigin.generic_ask _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, R : generic_route _ _ _ _ _ _ |- _ =>
             destruct H as (Row & Fast & _ & Pin & _); destruct R as (_ & _ & _ & Label & Pc); exact (Away _ _ Row Pin Fast Label Pc) end.
Qed.

(** Each caller satisfies the four rules, whichever arguments it received.
    The crossing rule therefore needs no condition on the callers. *)
Theorem every : ColdCrossing.ordinary (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs ptr Linked Services.
Proof using All.
  intros log i p u j q v rest D c how Cross Why Inv.
  exact (handlers log rest i p u j q v D c how Cross Why Inv
    (converted i D c how (proj1 (sent _ _ _ _ _ _ _ _ _ _ _ Cross Inv)))).
Qed.

(** The same call history now covers both kinds of getter. The runtime
    still has to lend the frame to the relocator and protect the table
    while the provider fills it. *)
Theorem safe :
  ColdPolicy.loans_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first T data hs storage frames gs ->
  ColdLinked.targets L ->
  (forall i, StackWindow.keeps (BufferedOrigin.lender first) (rt (files i))) ->
  StackWindow.full (BufferedOrigin.lender first) (call_machine first) ->
  locate (SelectReturn.caller_pc (call_machine first)) = None ->
  (forall p, label_pc (code (files start)) (call_label first) = Some p ->
    entry start (registered_frame (at_file V start)) first BufferedOrigin.ordinary) ->
  ColdEntryHistory.carries (extra:=extra) raw locate relocate V providers T data hs storage frames gs start BufferedOrigin.ordinary first ->
  ColdHistory.safety (extra:=extra) (loader:=loader) raw locate units relocate V providers start first.
Proof.
  intros Loans Targets Keeps Full Outside Root Tables.
  pose proof Named as (Good & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Free).
  exact (ColdCrossing.safe (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs ptr
    Linked Services Good Stack Grants Loans Free Targets Keeps Full Outside Root Tables Body every).
Qed.
End Image.
