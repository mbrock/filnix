(** Two calls can leave the same machine state. When the processor crosses
    into another file, the proof must therefore justify the child's entry for
    every call that could explain the crossing, and not only for the call that
    the selector chose.

    There are two kinds of caller. One received ordinary arguments, or a
    packet for a fixed function. The other is a variadic function that received
    a converted packet, and it keeps two argument lists. In this file we state
    what a caller must prove about its children and we prove it for each kind.
    For the second kind, we first follow the record of the call back to the
    packet that started it. The rest of the argument does not depend on how
    the caller started. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics Steps ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRep SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews ImageExtended FileCuts.
From Backend Require DirectManifest NextChoice BufferedOrigin BufferedEvent UniqueCheck NativeEntry Joint LibraryOffer
  LinkedRows PointerRuntime SelectReturn DirectEntry DirectGrants Ownership StackWindow PacketManifest PointerPlan
  JointFamilies JointInvariant JointPolicy JointCallProof JointReceipt JointPacketReceipt ReturnRows GetterVisit
  PushPlan Push ImagePolicy SendCut FixedActivation Indirect PointerBinding LocalExclude SharedExit BufferEntry
  BufferedChildDirect BufferedChildren PortableChildren PointerChild FixedSender FastEvent HitCursor HitMachine Hit HitReturn
  SelectReservation SelectIndirectWords SelectIndirectLink SelectFileExit ExitHistory ViewTransport ImageSeparation
  GenericMiss Refusal ConvertedLeave IndexedReport RemoteActual RemoteJoint RemoteRows RemoteVariadic RemoteFixedSite
  RemoteFixedRow RemoteMiss PacketRoot LinkedIR SenderHistory BackingCarry RemoteActivation RemoteHistory FromMiss MissEntry
  PointerPacket BufferedAccess BufferedChildFixed RemoteConsumer RemoteDispatchMiss Eligible JointItems Regs Amd64Compiled.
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
Variable marks : id -> bool.
Variable start : id.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let ptr := JointFamilies.ptr arms.
Let shared := SharedExit.at_label (extra:=extra) raw V providers.
Let entry := JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first.
Let finish := JointInvariant.finish (extra:=extra) raw locate V providers first.
Let called := NativeEntry.called_at_roots (extra:=extra) files locate units relocate V L start first.
Let why := explains_extended_roots (extra:=extra) files locate units relocate V L start first.
Let returned j d child y := exists o last, shared j d child child (Returned (SelectReturn.caller_pc (call_machine child))) y o last.

(** ## What a caller owes its children

    JointFamilies.v states the rule for a named call and the rule for a named
    packet. PointerChild.v states the rule for a pointer call whose tag
    matches, which enters the fast body. A pointer call whose tag does not
    match enters the public adapter of a fixed function, and we state that
    rule here. Each rule gives the child's entry facts and says nothing about
    its return. *)
Definition FastRow := PointerChild.FastRow (extra:=extra) raw locate units relocate V providers start first.
Definition MissRow i D c how := forall p u j q d child bound receive,
  PointerRuntime.reached (extra:=extra) raw locate units relocate V providers start first -> entry i D c how ->
  GenericMiss.miss_roots files locate relocate V L extra i p u j q D c how d child bound receive ->
  child_account files V L first extra j child bound -> BufferedOrigin.fixed_buffer child = true ->
  called j d child bound -> entry j d child bound.
Definition enters i D c how :=
  JointFamilies.DirectRow (extra:=extra) raw locate units relocate V providers start first i D c how /\
  JointFamilies.PacketRow (extra:=extra) raw locate units relocate V providers start first i D c how /\
  FastRow i D c how /\ MissRow i D c how.

Hypothesis Named : SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks start first.
Hypothesis Local : PointerPlan.named_only (JointFamilies.local arms).
Variable read : Z -> option Z.
Hypothesis Scan : forall i, RemoteFixedSite.combined raw locate V providers read ptr i = true /\ RemoteVariadic.stable V read i.

(** A mismatched tag enters the adapter of a fixed function. The image check
    compares the adapter's word with the code it must enter, so we need from
    the caller only the stack and the lock laws that it lends. *)
Lemma crossed_by both i D c how : RemoteFixedSite.scan raw locate V providers read both ptr i = true ->
  RemoteVariadic.stable V read i -> (entry i D c how -> PointerPacket.sends raw V providers i D c how) -> MissRow i D c how.
Proof using Named Local.
  intros Rows Stable Lends p u j q d child bound receive Child Entry Event Account Fixed Called.
  pose proof Named as (Good & _ & _ & _ & Laws & _ & Check & [Pass _] & _).
  refine (PointerPacket.activate (extra:=extra) raw locate units relocate V providers start first Good Laws Check Child
    i p u j q D c how d child bound receive Entry (Lends Entry) Event Account Fixed _ Called).
  intros a s cfg F ys words Ask Conv Plain Eq. rewrite Eq.
  exact (RemoteFixedRow.destination raw locate relocate V providers read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Stable Ask Conv Plain
    (proj1 (RemoteFixedSite.chosen raw locate units relocate V providers read library provide marks arms Local Pass both
      _ _ _ _ _ _ _ _ _ _ _ _ _ Rows Stable Ask))).
Qed.

(** Every binding except a converted packet satisfies the four rules. The
    existing proofs need the binding of this caller only, so the history of
    other callers does not matter. *)
Theorem standard both i D c how : RemoteFixedSite.scan raw locate V providers read both ptr i = true ->
  RemoteVariadic.stable V read i -> PointerBinding.valid c how -> enters i D c how.
Proof using Named Local.
  intros Rows Stable Valid. pose proof Named as (Good & Place & _ & _ & Laws & Offers & Check & Pass & _ & Load & Runtime & _).
  assert (Both : JointFamilies.DirectRow (extra:=extra) raw locate units relocate V providers start first i D c how /\
    JointFamilies.PacketRow (extra:=extra) raw locate units relocate V providers start first i D c how).
  { destruct (BufferedOrigin.fixed_buffer c) eqn:Fixed.
    - split.
      + exact (BufferedChildDirect.direct (extra:=extra) raw locate units relocate V providers start first Good Place Laws Check Runtime i D c how Fixed).
      + exact (BufferedChildren.push (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first
          Pass Offers Good Load Laws Check Runtime i D c how Fixed).
    - rewrite (Valid Fixed). exact (PortableChildren.ordinary (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first Named i D c Fixed). }
  split; [exact (proj1 Both)|]. split; [exact (proj2 Both)|]. split.
  - intros p u j q site b xs ys m F thread d A B w k child Child Entry Room Ne Unique Floor Ask Account Reached.
    destruct (PointerChild.fast (extra:=extra) raw locate units relocate V providers start first Good Laws Check Child
      i D c how p u j q site b xs ys m F thread d Entry
      (PointerChild.sender_for raw locate units relocate V providers start first i D c how Valid Entry)
      Room Ne Unique Floor Ask Account Reached) as (Pc & Here & _ & Next).
    exact (conj Pc (conj Here Next)).
  - apply (crossed_by both i D c how Rows Stable). intro Entry. left.
    exact (PointerChild.sender_for raw locate units relocate V providers start first i D c how Valid Entry).
Qed.

(** ## A caller that received a converted packet

    The record of this caller holds two argument lists and no more. Its stack
    bounds and its arguments come from the call that sent the packet, and that
    call may lie behind other calls that have returned since. We find the call
    in the history and start the adapter from it again. *)
Hypothesis Initial : FixedActivation.admission (at_file V start) (files start) first.
Definition eligible i D c how := forall k p u q B b prev recv, PacketRoot.adapter c = true ->
  GenericMiss.miss_roots files locate relocate V L extra k p u i q B b prev D c how recv ->
  Eligible.eligible (program (files i)) (call_function c) = true.

Lemma received_by i D c how : entry i D c how -> eligible i D c how ->
  PointerBinding.valid c how \/
  PacketRoot.adapter c = true /\ exists K ro site ys words rc, how = BufferedOrigin.packet ys (call_arguments c) /\
    MissEntry.entry (active_world V i D) (program (files i)) c K ro site ys words rc.
Proof using Named Initial.
  intros ((log & rest & q0 & _ & _ & Why) & _) Eligible. pose proof Named as (Good & _ & _ & _ & Laws & _ & Check & _).
  destruct (proj1 (RemoteHistory.history (extra:=extra) raw locate units relocate V providers start first _ _ _ _ _ _ _ Why) eq_refl)
    as [->|(k & p & u & q & B & b & prev & recv & tail & ys & xs & -> & Bound & Event & Account & Kind)]; [left; now intro|].
  destruct Kind as [[On _]|[Adapter Args]]; [left; intro Off; congruence|].
  right. split; [exact Adapter|].
  pose proof (proj2 (BackingCarry.carried files V _ _ _ _ _ _ _ _ _ _ _ _ _
    (RemoteActivation.initial raw V providers start first Initial) Why)) as Backs.
  pose proof (proj2 (SenderHistory.carried files V first _ _ _ _ _ _ _ _ _ _ _ _ Why)) as Anchors.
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

Lemma combined_eligible i D c how : eligible i D c how.
Proof using Named Local Scan.
  intros k p u q B b prev recv Adapter (a & s & cfg & F & zs & words & fr & Ask & _ & Eq & _).
  pose proof Named as (_ & _ & _ & _ & _ & _ & _ & [Pass _] & _). destruct (Scan k) as [Rows Stable].
  destruct (RemoteFixedSite.chosen raw locate units relocate V providers read library provide marks arms Local Pass true
    _ _ _ _ _ _ _ _ _ _ _ _ _ Rows Stable Ask) as [_ Body].
  assert (Same : call_function c = call_function a) by now rewrite Eq. rewrite <- Same in Body.
  exact (proj1 (Body eq_refl (proj1 (proj1 (andb_true_iff _ _) Adapter)))).
Qed.

(** The adapter's entry lends the same stack as any other buffered entry. The
    four rules therefore hold for the second kind of caller as well. *)
Theorem converted both i D c how : RemoteFixedSite.scan raw locate V providers read both ptr i = true ->
  RemoteVariadic.stable V read i -> eligible i D c how -> entry i D c how -> enters i D c how.
Proof using Named Local Initial.
  intros Rows Stable Test Here. destruct (received_by i D c how Here Test) as [Valid|(Adapter & K & ro & site & ys & words & rc & -> & Miss)];
    [exact (standard both i D c how Rows Stable Valid)|].
  pose proof Named as (Good & Place & _ & _ & Laws & Offers & Check & Pass & _ & Load & Runtime & _).
  split; [|split; [|split]].
  - exact (BufferedChildDirect.converted (extra:=extra) raw locate units relocate V providers start first Good Place Laws Runtime
      i D c K ro site ys words rc (fun j _ _ _ _ _ => proj1 (forallb_forall _ _) Check j (Ownership.full _ j)) Initial Adapter Miss).
  - exact (BufferedChildren.converted (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first
      Pass Offers Good Load Laws Check Runtime i D c K ro site ys words rc Initial Adapter Miss).
  - exact (PointerChild.converted (extra:=extra) raw locate units relocate V providers start first Good Laws Check
      i D c K ro site ys words rc Initial Adapter Miss).
  - apply (crossed_by both i D c _ Rows Stable). intros (_ & _ & _ & _ & _ & _ & Frame & _). right.
    exact (BufferedChildDirect.converted_access raw V providers start first i D c K ro site ys words rc Initial Adapter Miss Frame).
Qed.

(** ## From the child's entry to the child's body

    The body rule proves a function from its entry label. Before we can use it
    we must connect the child's return to the frame that the caller suspended.
    We do this once here, and every kind of call supplies its own receipt. *)
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let inv := RemoteJoint.inv (extra:=extra) ptr raw locate units relocate V providers start first Linked Services shared.
Hypothesis Body : forall rest i D c how p, PointerBinding.valid c how -> entry i D c how -> finish rest i D c how ->
  label_pc (code (files i)) (call_label c) = Some p ->
  RemoteJoint.body (extra:=extra) ptr raw locate units relocate V providers start first Linked Services shared rest i D c how p (call_machine c).
Lemma begin rest i p j q D c how receive d child bound : let k := address_of (addr (files i)) (S p) in
  PointerBinding.valid child bound -> tied child bound -> entry j d child bound ->
  label_pc (code (files j)) (call_label child) = Some q ->
  SelectReturn.caller_pc (call_machine child) = k -> locate k = Some (i,S p) ->
  (forall y, returned j d child y -> StackWindow.full (BufferedOrigin.lender first) y -> receive y) ->
  inv ((Suspend i (S p) D c receive,how)::rest) j j d child bound q (call_machine child).
Proof using Body.
  intros k Valid Tie Child Label Pc Here Receive. left. split; [reflexivity|]. split.
  - split; [exact Tie|]. split; [exact Pc|]. exists []. split; [apply begin_at; exact Label|constructor].
  - apply Body; [exact Valid|exact Child| |exact Label].
    intros y Actual. change (locate (SelectReturn.caller_pc (call_machine child))) with (locate (SelectReturn.caller_pc (call_machine child))).
    rewrite Pc,Here. intro Full. do 3 eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (Receive y Actual Full)|intro; exact Actual].
Qed.

(** ## What the caller's instruction tells us

    The caller's own proof has already checked the instruction that crosses.
    It is a named call, or it is a pointer call that the pointer test accepted.
    This fixes which explanations of the crossing are possible. *)
Lemma sent log rest i p u j q v D c how :
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v -> inv rest i i D c how p u ->
  entry i D c how /\ ImagePolicy.prefix files locate relocate i c p u /\ pushable files i p u /\
  v = push_address u (address_of (addr (files i)) (S p)) /\
  exists x, nth_error (code (files i)) p = Some x /\ foreign files locate relocate i x u = Some (j,q) /\
    JointInvariant.physical ptr raw locate relocate V providers i D j q how c p x u.
Proof using Type.
  intros (_ & _ & _ & op & suf & args & h & At & Step) [(_ & (_ & _ & Prefix) & Entry & exit & _ & _ & _ & Cur)|[Bad _]]; [|contradiction].
  destruct (JointPolicy.choose (private:=extra) raw locate units relocate V providers i D how _ Linked (Services i) c
    (fun _ => BufferEntry.owned) (fun _ => exit)
    (JointInvariant.initial raw V providers i c) p u op suf args h j q v Cur At Step)
    as (accept & [[Bad _]|[Physical _]] & _); [contradiction|].
  pose proof (proj1 (UniqueCheck.away files locate relocate i _ _ _ _ _ _ _ Step)) as Away.
  split; [exact Entry|]. split; [exact Prefix|]. split.
  - assert (Out : ImagePolicy.leaves files locate relocate i (Ins op suf args) u <> false).
    { unfold ImagePolicy.leaves. rewrite Away. discriminate. }
    unfold files,owner in At. inversion Cur as [p0 u0 Run|p0 u0 op' suf' args' y Here Stay]; subst.
    2: { unfold y in *. rewrite At in Here. injection Here as <- <- <-. exact (False_rect _ (Out Stay)). }
    destruct Run as (_ & cut & rep & l & _ & _ & Tree).
    unfold SelectRouting.run_by in Tree. cbn [JointInvariant.mode JointPolicy.mode] in Tree.
    inversion Tree as [|l0 m0 p0 u0 name Here Move Tail|l0 p0 u0 op' suf' args' y Here Access Stay Next Halted Progress|
      l0 p0 u0 op' suf' args' accept' y Here Access Leave Ask Resume]; subst; [rewrite At in Here; discriminate| |].
    + unfold y in *. rewrite At in Here. injection Here as <- <- <-. exact (False_rect _ (Out Stay)).
    + unfold y in *. rewrite At in Here. injection Here as <- <- <-.
      destruct Ask as [[[Bad _]|(dst & pc & _ & Room & _)]|(service & No & _)];
        [contradiction|exact Room|discriminate (eq_trans (eq_sym Away) No)].
  - split.
    + unfold step in Step. rewrite Away in Step. unfold enter_local in Step. destruct (_ && _)%bool; [now inversion Step|discriminate].
    + exists (Ins op suf args). exact (conj At (conj Away Physical)).
Qed.

(** A getter runs on behalf of the caller. It starts no source function, so
    the proof of the visit does not look at the caller's binding. *)
Lemma getter log rest i p u j q v D c how n x receive :
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v -> inv rest i i D c how p u ->
  nth_error (code (files i)) p = Some x -> getter_route files locate i j q n ->
  helper_form x = ins0 "call" [plt (getter_symbol (name_text n))] ->
  ReturnRows.requested raw V providers i D c how j n x u receive ->
  inv ((Suspend i (S p) D c receive,how)::rest) j i D c how q v.
Proof using Named.
  intros Cross Inv At Route Form Ask. destruct Named as (Good & _).
  destruct (sent _ _ _ _ _ _ _ _ _ _ _ Cross Inv) as (Entry & Prefix & Room & _ & y & At' & Away & (_ & Get & _)).
  rewrite At in At'. injection At' as <-.
  destruct (GetterVisit.visit (extra:=extra) raw locate units relocate V providers start first
    i D c how log rest j q p x u n receive v (Good i) (Good j) Entry Prefix Cross At Away Room (Get n Form) Route Form Ask) as (state & Now & Visit).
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
Lemma arrive log rest i p u j q v D c how d child bound receive :
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  v = call_machine child -> label_pc (code (files j)) (call_label child) = Some q ->
  why (into i p u j q::log) ((Suspend i (S p) D c receive,how)::rest) j j d child bound -> called j d child bound.
Proof using Type.
  intros (Run & _ & _ & op & suf & args & h & At & Step) -> Label Why.
  exists (into i p u j q::log),((Suspend i (S p) D c receive,how)::rest),q.
  split; [exact (execute files locate relocate start first log i p u op suf args h j q (Some (into i p u j q)) _ Run At Step)|exact (conj Label Why)].
Qed.
Lemma direct log rest i p u j q v D c how site b xs m F thread d name :
  let A := files i in let B := files j in let w := active_world V i D in
  let k := address_of (addr A) (S p) in let child := invoke b xs m u k in
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  why log rest i i D c how -> inv rest i i D c how p u -> enters i D c how ->
  overrides files units i name j q -> direct_route L A B site b q ->
  (direct_ask w A c site b xs m p u F thread d name \/
    (BufferedOrigin.buffered c = true /\ BufferedOrigin.direct_ask w A c how site b xs m p u F thread d name)) ->
  child_account files V L first extra j child BufferedOrigin.ordinary ->
  inv ((Suspend i (S p) D c (receives_roots L extra A B w d F child k site xs m),how)::rest) j j d child BufferedOrigin.ordinary q v.
Proof using Named Body.
  intros A B w k child Cross Why Inv (Direct & _) Over Route Ask Account. pose proof Named as (_ & _ & Envs & _).
  destruct (sent _ _ _ _ _ _ _ _ _ _ _ Cross Inv) as (Entry & _ & Room & -> & _).
  assert (Called : called j d child BufferedOrigin.ordinary).
  { refine (arrive log rest i p u j q _ D c how d child _ (receives_roots L extra A B w d F child k site xs m) Cross eq_refl (proj2 (proj2 Route)) _). destruct Ask as [Ord|[Buf Ask]].
    - eapply ImageExtended.override_call; eassumption.
    - eapply ImageExtended.buffered_call; [exact Why| |exact Account]. eapply BufferedEvent.public; eassumption. }
  destruct (Direct p u j q site b xs m F thread d name Entry Room Over Route Ask Account Called) as (Pc & Here & Child).
  refine (begin rest i p j q D c how _ d child _ (fun _ => eq_refl) I Child (proj2 (proj2 Route)) Pc Here _).
  intros y Actual Full.
  destruct (JointReceipt.direct (extra:=extra) raw locate units relocate V providers start first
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
  inv ((Suspend i (S p) D c (generic_receives_roots L extra A B w d F child k site xs m),how)::rest) j j d child BufferedOrigin.ordinary q v.
Proof using Named Body.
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
  destruct (JointPacketReceipt.packet (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first Good Pass
    i D c how j q p u site b xs m F thread d r y Envs Offers Entry Child Get Def Route Event Actual Full) as (_ & o & last & Delivery & Accepted & _).
  exists o,last. exact (conj Delivery Accepted).
Qed.

(** ## Pointer calls

    A matching tag enters the fast body, which returns through the register
    convention. The caller converts the arguments before the call and converts
    the result after it, so the receipt speaks of the caller's own site. *)
Lemma fast log rest i p u j q v D c how : PointerRuntime.reached (extra:=extra) raw locate units relocate V providers start first ->
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  why log rest i i D c how -> inv rest i i D c how p u -> enters i D c how ->
  unique_line files locate i (S p) -> JointInvariant.checked raw locate V providers i u ->
  Push.fast (extra:=extra) files locate relocate V L first inv i p u j q v rest D c how.
Proof using Named Body.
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
  { refine (arrive log rest i p u j q _ D c how d C _ (FastEvent.fast_receives_roots extra L A B w d F C k site xs m) Cross eq_refl Label _).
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
Lemma miss_by log rest i p u j q v D c how : LinkedRows.environments L ->
  PointerRuntime.reached (extra:=extra) raw locate units relocate V providers start first ->
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  why log rest i i D c how -> inv rest i i D c how p u -> MissRow i D c how ->
  RemoteConsumer.fixed_child (extra:=extra) raw locate units relocate V providers start first Linked Services arms rest i p u j q v D c how.
Proof using Body.
  intros Envs Runtime Cross Why Inv Miss d child bound receive Event Account On.
  destruct (sent _ _ _ _ _ _ _ _ _ _ _ Cross Inv) as (Entry & _ & _ & -> & _).
  destruct (GenericMiss.grounded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Event) as (Machine & Label & _).
  assert (Reached : why (into i p u j q::log) ((Suspend i (S p) D c receive,how)::rest) j j d child bound) by (eapply missed_call; eassumption).
  pose proof (arrive log rest i p u j q _ D c how d child bound receive Cross (eq_sym Machine) Label Reached) as Called.
  pose proof (Miss p u j q d child bound receive Runtime Entry Event Account On Called) as Child.
  pose proof (threaded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reached) as [Tie _].
  destruct Event as (a & s & cfg & F & ys & words & fr & Ask & Conv & Eq & Bound & Frame & Reply).
  pose proof Ask as (_ & _ & _ & _ & [Here _] & xs & f & label & tag & thread & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    _ & _ & _ & Check & _ & _ & Raw & Cont & _ & [Prov _] & [Ret _] & _).
  fold owner files in Machine. rewrite <- Machine. refine (begin rest i p j q D c how receive d child bound _ Tie Child Label _ Here _).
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

Lemma miss log rest i p u j q v D c how d child bound receive : PointerRuntime.reached (extra:=extra) raw locate units relocate V providers start first ->
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  why log rest i i D c how -> inv rest i i D c how p u -> enters i D c how ->
  GenericMiss.miss_roots files locate relocate V L extra i p u j q D c how d child bound receive ->
  child_account files V L first extra j child bound -> BufferedOrigin.fixed_buffer child = true ->
  inv ((Suspend i (S p) D c receive,how)::rest) j j d child bound q v.
Proof using Named Body.
  intros Runtime Cross Why Inv (_ & _ & _ & Miss). pose proof Named as (_ & _ & Envs & _).
  exact (miss_by log rest i p u j q v D c how Envs Runtime Cross Why Inv Miss d child bound receive).
Qed.

(** ## Every explanation of a crossing

    We can now go through the explanations. The instruction rules some of them
    out. Two of the others need no rule from the caller. A refused packet
    returns to the caller without starting the function, and a converted
    packet starts the private body of a variadic function, which has its own
    proof. *)
Hypothesis Sites : RemoteMiss.sites raw V providers locate marks read ptr.
Hypothesis Child : forall i os x, ptr i os x = true -> PointerRuntime.reached (extra:=extra) raw locate units relocate V providers start first.
Hypothesis Grants : DirectGrants.guarded_grants files V first locate relocate.
Hypothesis Supply : Joint.Supply_roots (extra:=extra) raw units V providers locate relocate library provide marks start first.

(** The caller may itself have entered through an adapter. In that case
    we need its eligibility, but we do not check its whole body again.
    The fixed and variadic children use the same suspended frame. *)
Theorem dispatch log rest i p u j q v D c how os :
  PointerRuntime.reached (extra:=extra) raw locate units relocate V providers start first ->
  RemoteFixedSite.check raw locate V providers read ptr i = true -> RemoteVariadic.stable V read i ->
  eligible i D c how ->
  Amd64Compiled.force_pieces (Regs.module_code_allocated (program (files j))) = Some os ->
  RemoteDispatchMiss.providers_at raw locate units relocate V providers library read i j os = true ->
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  why log rest i i D c how -> inv rest i i D c how p u ->
  (forall d child bound receive site ys K ro words rc,
    RemoteActual.origin (extra:=extra) raw locate relocate V providers (Suspend i (S p) D c receive) how j d child bound site ->
    bound = BufferedOrigin.packet ys (call_arguments child) -> entry j d child bound ->
    MissEntry.entry (active_world V j d) (program (files j)) child K ro site ys words rc ->
    RemoteDispatchMiss.nested (extra:=extra) raw locate units relocate V providers start first arms Linked Services j d child ys site os) ->
  Push.missed (extra:=extra) files locate relocate V L first inv i p u j q v rest D c how.
Proof using Named Local Initial Body Grants Supply.
  intros Runtime Rows Stable Test Built Checked Cross Why Inv Other.
  pose proof Named as (Good & _ & Envs & _ & Laws & _ & Check & [Pass _] & _).
  pose proof (proj1 (sent _ _ _ _ _ _ _ _ _ _ _ Cross Inv)) as Entry.
  pose proof (proj2 (JointItems.rows raw units V providers locate relocate library provide marks
    (JointFamilies.dyn arms) (JointFamilies.local arms) Pass j os Built)) as AllRows.
  refine (RemoteDispatchMiss.missed (extra:=extra) raw locate units relocate V providers library start first arms Linked Services
    provide marks read log rest i p u j q v D c how os (SendCut.named_image raw V providers _ _ _ _ _ _ _ _ Named)
    Runtime Initial Grants Supply (proj1 (proj1 (andb_true_iff _ _) (proj1 (forallb_forall _ _) Check j (Ownership.full _ j))))
    (fun k _ _ _ _ _ => proj1 (forallb_forall _ _) Check k (Ownership.full _ k)) Built
    (RemoteDispatchMiss.entries raw locate units relocate V providers library provide marks _ j os AllRows)
    Stable Checked Cross Why Entry (miss_by log rest i p u j q v D c how Envs Runtime Cross Why Inv _) Other).
  exact (proj2 (proj2 (proj2 (converted false i D c how Rows Stable Test Entry)))).
Qed.

(** The loader reads the same slots as the fixed scan and its adapter
    supplement. A converted caller has a recorded sender. We recover
    eligibility from that sender's check, even after intervening calls. *)
Definition loader (pointer : JointInvariant.test count) := forallb (fun i => RemoteFixedSite.check raw locate V providers read pointer i &&
  RemoteDispatchMiss.caller raw locate units relocate V providers library read i) (Ownership.enumerate count).

Lemma scanned_eligible i D c how : loader ptr = true -> (forall k, RemoteVariadic.stable V read k) -> eligible i D c how.
Proof using Named.
  intros Load Stable k r t z B b prev recv Adapter Event. pose proof (proj1 Named) as Good.
  destruct (Good i) as (_ & _ & (src & Built & _) & _).
  pose proof (proj2 (proj1 (andb_true_iff _ _) (proj1 (forallb_forall _ _) Load k (Ownership.full _ k)))) as Rows.
  pose proof (RemoteDispatchMiss.checked raw locate units relocate V providers library read k i src Rows Built) as Checked.
  destruct (RemoteDispatchMiss.provider (extra:=extra) raw locate units relocate V providers library read k i src r t z B b prev D c how recv
    (Good i) (Stable k) Checked Event Adapter) as [[s Row] _].
  exact (proj1 (RemoteVariadic.inspected raw owner V locate read k i _ _ s D (Stable k) Row)).
Qed.

Theorem scanned log rest i p u j q v D c how :
  loader ptr = true -> (forall k, RemoteVariadic.stable V read k) ->
  PointerRuntime.reached (extra:=extra) raw locate units relocate V providers start first ->
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  why log rest i i D c how -> inv rest i i D c how p u ->
  (forall os, Amd64Compiled.force_pieces (Regs.module_code_allocated (program (files j))) = Some os ->
    forall d child bound receive site ys K ro words rc,
    RemoteActual.origin (extra:=extra) raw locate relocate V providers (Suspend i (S p) D c receive) how j d child bound site ->
    bound = BufferedOrigin.packet ys (call_arguments child) -> entry j d child bound ->
    MissEntry.entry (active_world V j d) (program (files j)) child K ro site ys words rc ->
    RemoteDispatchMiss.nested (extra:=extra) raw locate units relocate V providers start first arms Linked Services j d child ys site os) ->
  Push.missed (extra:=extra) files locate relocate V L first inv i p u j q v rest D c how.
Proof using Named Local Initial Body Grants Supply.
  intros Load Stable Runtime Cross Why Inv Other. pose proof (proj1 Named) as Good.
  pose proof (fun k => proj1 (andb_true_iff _ _) (proj1 (forallb_forall _ _) Load k (Ownership.full _ k))) as Rows.
  destruct (Good j) as (_ & _ & (os & Build & _) & _).
  refine (dispatch log rest i p u j q v D c how os Runtime (proj1 (Rows i)) (Stable i) _ Build
    (RemoteDispatchMiss.checked raw locate units relocate V providers library read i j os (proj2 (Rows i)) Build)
    Cross Why Inv (Other os Build)).
  exact (scanned_eligible i D c how Load Stable).
Qed.

(** Only a pointer instruction needs the rule for a missed signature.
    The other eight handlers do not depend on how we checked the body. *)
Lemma handlers_by log rest i p u j q v D c how :
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  why log rest i i D c how -> inv rest i i D c how p u -> enters i D c how ->
  RemoteVariadic.stable V read i ->
  (PointerRuntime.reached (extra:=extra) raw locate units relocate V providers start first ->
    Push.missed (extra:=extra) files locate relocate V L first inv i p u j q v rest D c how) ->
  Push.handlers (extra:=extra) files locate units relocate V L first inv i p u j q v rest D c how.
Proof using Named Local Initial Body Sites Child.
  intros Cross Why Inv Enter Stable Missed.
  destruct (sent _ _ _ _ _ _ _ _ _ _ _ Cross Inv) as (Entry & _ & Room & _ & x & At & _ & (Kind & _ & Single)).
  assert (Gets : Push.getter files locate V inv i p u j q v rest D c how /\ Push.buffered_getter files locate V inv i p u j q v rest D c how).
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
    pose proof (Child _ _ _ On) as Runtime.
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
    + exact (Missed Runtime).
    + exact (RemoteMiss.refused (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first Linked Services
        read log rest i p u j q v D c how Named Local Initial Sites Stable Cross Entry).
    + intros d child receive Out. exfalso. destruct Kind as [(-> & _ & Next)|[-> Away]].
      * eapply ImageSeparation.outgoing_not_fast; eassumption.
      * inversion Out; subst; cbn zeta in *.
        -- match goal with H : BufferedOrigin.direct_ask _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ => destruct H as (_ & _ & _ & _ & _ & _ & E & _) end. discriminate (eq_trans (eq_sym E) At).
        -- match goal with H : BufferedOrigin.ask _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ => destruct H as (_ & E & _) end. discriminate (eq_trans (eq_sym E) At).
        -- match goal with H : BufferedOrigin.generic_ask _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, R : generic_route _ _ _ _ _ _ |- _ =>
             destruct H as (Row & Fast & _ & Pin & _); destruct R as (_ & _ & _ & Label & Pc); exact (Away _ _ Row Pin Fast Label Pc) end.
Qed.

Theorem handlers log rest i p u j q v D c how :
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  why log rest i i D c how -> inv rest i i D c how p u -> enters i D c how ->
  Push.handlers (extra:=extra) files locate units relocate V L first inv i p u j q v rest D c how.
Proof using All.
  intros Cross Why Inv Enter. destruct (Scan i) as [Rows Stable].
  refine (handlers_by log rest i p u j q v D c how Cross Why Inv Enter Stable _). intro Runtime.
  pose proof Named as (Good & _ & Envs & _ & Laws & _ & Check & [Pass _] & _).
  pose proof (proj1 (sent _ _ _ _ _ _ _ _ _ _ _ Cross Inv)) as Entry.
  refine (RemoteConsumer.missed_by (extra:=extra) raw locate units relocate V providers start first Linked Services arms
    log rest i p u j q v D c how Why (miss_by log rest i p u j q v D c how Envs Runtime Cross Why Inv (proj2 (proj2 (proj2 Enter)))) _).
  intros d child bound receive Event Account Adapter.
  pose proof Event as (a & s & cfg & F & ys & words & fr & Ask & _ & Eq & _).
  destruct (RemoteFixedSite.chosen raw locate units relocate V providers read library provide marks arms Local Pass true
    _ _ _ _ _ _ _ _ _ _ _ _ _ Rows Stable Ask) as [_ Body0].
  assert (Same : call_function child = call_function a) by now rewrite Eq.
  rewrite <- Same in Body0. destruct (Body0 eq_refl (proj1 (proj1 (andb_true_iff _ _) Adapter))) as (Test & Plain & Link & Simple).
  exact (proj1 (RemoteRows.missed (extra:=extra) ptr raw locate units relocate V providers start first Linked Services shared
    library provide marks (JointFamilies.dyn arms) (JointFamilies.local arms) log rest i p u j q v D c how d child bound receive
    Good Laws Check Runtime Initial Envs Pass Grants Supply Cross Why Entry Event Account Test Plain Link Simple)).
Qed.

(** Each caller satisfies the four rules, whichever arguments it received.
    The crossing rule therefore needs no condition on the callers. *)
Theorem every : RemoteJoint.Every (extra:=extra) ptr raw locate units relocate V providers start first Linked Services shared.
Proof using All.
  intros log i p u j q v rest D c how Cross Why Inv.
  exact (handlers log rest i p u j q v D c how Cross Why Inv
    (converted true i D c how (proj1 (Scan i)) (proj2 (Scan i)) (combined_eligible i D c how)
      (proj1 (sent _ _ _ _ _ _ _ _ _ _ _ Cross Inv)))).
Qed.

(** A converted body may make a local call. Only that call needs a
    restart rule for the fixed function in the destination listing. *)
Definition nested := forall i p D c how j os,
  Amd64Compiled.force_pieces (Regs.module_code_allocated (program (files j))) = Some os ->
  forall d child bound receive site ys K ro words rc,
  RemoteActual.origin (extra:=extra) raw locate relocate V providers (Suspend i (S p) D c receive) how j d child bound site ->
  bound = BufferedOrigin.packet ys (call_arguments child) -> entry j d child bound ->
  MissEntry.entry (active_world V j d) (program (files j)) child K ro site ys words rc ->
  RemoteDispatchMiss.nested (extra:=extra) raw locate units relocate V providers start first arms Linked Services j d child ys site os.

Theorem every_scanned : loader ptr = true -> (forall i, RemoteVariadic.stable V read i) -> nested ->
  RemoteJoint.Every (extra:=extra) ptr raw locate units relocate V providers start first Linked Services shared.
Proof using Named Local Initial Body Sites Child Grants Supply.
  intros Load Stable Other log i p u j q v rest D c how Cross Why Inv.
  pose proof (proj1 (proj1 (andb_true_iff _ _) (proj1 (forallb_forall _ _) Load i (Ownership.full _ i)))) as Rows.
  refine (handlers_by log rest i p u j q v D c how Cross Why Inv
    (converted false i D c how Rows (Stable i) (scanned_eligible i D c how Load Stable)
      (proj1 (sent _ _ _ _ _ _ _ _ _ _ _ Cross Inv))) (Stable i) _).
  intro Runtime. exact (scanned log rest i p u j q v D c how Load Stable Runtime Cross Why Inv (Other i p D c how j)).
Qed.
End Image.
