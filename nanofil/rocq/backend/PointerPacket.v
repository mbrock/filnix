(** A fixed adapter receives a packet even when its caller also
    entered through an adapter. We transfer the caller's stack and
    root guarantees to the new activation. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Semantics Steps ExternalMachine.
From Backend Require PointerRuntime ColdRequest.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRep SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews ImageExtended FileCuts.
From Backend Require DirectManifest NextChoice BufferedOrigin BufferedEvent NativeEntry LinkedRows SelectReturn
  DirectEntry DirectGrants Ownership StackWindow EntryCarry JointFamilies FixedActivation JointInvariant
  PointerTarget PointerReady FastEvent FixedSender Indirect PacketRoot.
Local Open Scope Z_scope.
Section Image.
Context {extra : list Values.ptr}.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable start : id.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let entry := JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first.
Let called := NativeEntry.called_at_roots (extra:=extra) files locate units relocate V L start first.
From Backend Require Import SelectRetained SelectContext Amd64Procedure.
From Backend Require DirectInventory ViewTransport ColdOrigin BufferCells BufferEntry FromMiss GenericMiss
  PointerChild PointerBinding PointerMiss MissPacket MissHeap PacketTransfer SelectCrossProtect Room
  PointerDestination LibraryOffer PointerPlan Joint BufferedAccess BufferedChildFixed.
Hypothesis Good : forall i, built (files i).
Hypothesis Laws : forall i, view_laws files V i.
Hypothesis Check : forallb (fun i => DirectEntry.check V first i (program (files i))) (Ownership.enumerate count) = true.
Hypothesis Runtime : PointerRuntime.reached (extra:=extra) raw locate units relocate V providers start first.

(** The sender lends its stack in one of two ways. A caller with a valid
    binding has the contract of a fixed entry. A variadic caller that
    received a converted packet has its public stack bounds, and the first
    call of the image supplies the laws for the thread's lock. *)
Definition sends i D c how := let w := active_world V i D in let md := program (files i) in
  FixedSender.ready w md c how \/ BufferedAccess.ready w md c /\ BufferedChildFixed.stores V D i md c.

Section History.
Context {loader : option ColdRequest.snapshot}.
Hypothesis Honesty : PointerRuntime.reached_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first.
Let reached := JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first.
Let seen := NativeEntry.called_at_with (extra:=extra) (loader:=loader) files locate units relocate V L start first.
(** The packet carries the converted arguments to the fixed entry. The
    child inherits the sender's stack limits and thread header. *)
Lemma packet_with i j D d c how p u q a s cfg F ys words fr :
  let w := active_world V i D in let dst := active_world V j d in let A := files i in let B := files j in
  let child := BufferedOrigin.with_arguments a ys in let bound := BufferedOrigin.packet ys (call_arguments a) in
  reached i D c how -> sends i D c how ->
  GenericMiss.generic_entry_roots files locate relocate V L extra i p u j q D c how d a s cfg F ->
  variadic_func (call_function a) = false ->
  indirect_call_conv (call_function a) (site_result s) (site_args s) (call_arguments a) = Some (Converted ys words) ->
  packet_frame (call_function a) (ys,call_arguments a) = Some fr ->
  child_account files V L first extra j child bound -> seen j d child bound ->
  FixedActivation.target dst B child -> Room.fits (program B) (call_function a) (site_args s) = true -> reached j d child bound.
Proof.
  intros w dst A B child bound Entry Ready Ask Fixed Conv Bind Account Called Target Fits.
  pose proof Ask as Event.
  assert (Access : FixedSender.ready w (program A) c how \/ BufferedAccess.ready w (program A) c) by (unfold sends in Ready; cbv zeta in Ready; tauto).
  assert (Pres : preservation w (program A) c)
    by (destruct Access as [R|R]; [exact (FixedSender.preservation _ _ _ _ R)|exact (BufferedAccess.preserve _ _ _ R)]).
  destruct Entry as (_ & _ & _ & Honest & _ & [Limit Keep] & Frame & Space & _).
  destruct Ask as (_ & _ & Route & _ & [Unique Outside] & xs & f & symbol & sig & thread & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    _ & Found & _ & Test & Label & Pc & Raw & Cont & Context & [(Valid & _ & Base & Loan & Less & Links & Rows & Map) Args] & Enter & Reg & _).
  assert (Ne : i <> j).
  { unfold foreign in Route. destruct (destination _ _ _ _ _ _) as [[k r]|]; [|discriminate]. destruct (Fin.eq_dec i k); [discriminate|]. congruence. }
  pose proof (find_fn_in _ _ _ Found) as Member.
  rewrite (proj1 (environment_base _ _ _ (proj2 (proj2 (proj2 (Good j)))))) in Member.
  assert (Fn : call_function a = f) by now rewrite Raw.
  assert (Lab : call_label a = symbol) by now rewrite Raw.
  rewrite <- Fn in Member,Test,Label. rewrite <- Lab in Label,Pc.
  pose proof (FromMiss.enough _ _ _ _ _ _ Conv) as Enough.
  destruct (BufferCells.bind F w a s Test Enough Enter) as (ys' & words' & _ & _ & Conv' & _ & _ & Pointers & Canon).
  rewrite Conv in Conv'. injection Conv' as <- <-.
  pose proof (proj1 (Bool.andb_true_iff _ _) (proj1 (forallb_forall _ _) Check j (Ownership.full _ j))) as [Inventory _].
  let t := constr:(active_world V j D) in change (DirectInventory.check t (program B) (call_machine first) = true) in Inventory.
  assert (Static : static_link (active_world V j D) (program B) (call_machine c) (limit (call_machine c))).
  { apply (DirectInventory.static _ _ first c Inventory).
    - split; [exact Limit|]. intros x H. exact (Keep x (ViewTransport.meta V D j i x H)).
    - intros z info Listed. apply (proj1 (proj2 (entry_origins _ _ _ Pres))). exact (ViewTransport.origin V D j i _ _ Listed). }
  apply child_facts in Account as [Account Roots].
  destruct (proj1 Account) as [Local Global].
  destruct Context as (_ & _ & _ & _ & Slots). rewrite Base in Slots.
  pose proof (MissPacket.cross_packet V D i j (program A) (program B) c how F a thread d (rt A) s ys words fr
    Valid Access Honest Static (DirectInventory.own _ _ first Inventory)
    (requirements files V j D child (Laws j) Member Local) Member Fixed Label Test Enough Conv Bind Pointers Canon Base Loan Less Enter Links Rows (conj Map Slots) Args Reg) as Packet.
  pose proof Enter as (Ret & Low & Align & _ & Lim & TLS & _ & State & _). rewrite Base in Lim,TLS.
  assert (Law : BufferedOrigin.laws dst (program B) child).
  { assert (Either : (ImageOrigin.source w (program A) c \/ BufferedOrigin.laws w (program A) c) \/
      exists h B0 root, FixedActivation.admission (at_file V h) B0 root /\ tls (call_machine c) = tls (call_machine root)).
    { destruct Ready as [R|[_ [R|R]]]; [|left; now right|now right]. left.
      destruct (FixedSender.cases _ _ _ _ R) as [[S _]|[S _]]; [now left|now right]. }
    constructor.
    - exact (DirectInventory.fast dst _ first Inventory).
    - exact (DirectInventory.imports dst _ first Inventory).
    - destruct Packet as (_ & _ & _ & _ & _ & _ & _ & _ & _ & z & K & ro & he & _ & _ & _ & _ & _ & _ & Cache & _).
      intros n Val. destruct (DirectInventory.values dst _ first Inventory child K ro Cache (EntryCarry.pending files V j d child Global) n Val) as [(g & flag & G & obj & O)|Fn0]; [left; exists g,flag,obj;auto|now right].
    - change (tls (call_machine child) = tls (call_machine c)) in TLS. rewrite TLS. destruct Either as [[R|R]|(h & B0 & root & R & Same)]; [|exact (BufferedOrigin.scalar _ _ _ R)|].
      2: { rewrite Same. unfold FixedActivation.admission in R. destruct (BufferedOrigin.fixed_buffer root).
        - exact (BufferedOrigin.scalar _ _ _ (proj1 (proj2 R))).
        - exact (payload_stable _ _ _ R). }
      apply ColdOrigin.source_entry in R as [R|R]; [exact (payload_stable _ _ _ R)|exact (PacketRoot.Generic.payload_stable _ _ _ R)].
    - change (tls (call_machine child) = tls (call_machine c)) in TLS. rewrite TLS. destruct Either as [[R|R]|(h & B0 & root & R & Same)]; [|exact (BufferedOrigin.pointer _ _ _ R)|].
      2: { rewrite Same. unfold FixedActivation.admission in R. destruct (BufferedOrigin.fixed_buffer root).
        - exact (BufferedOrigin.pointer _ _ _ (proj1 (proj2 R))).
        - exact (pointer_stable _ _ _ R). }
      apply ColdOrigin.source_entry in R as [R|R]; [exact (pointer_stable _ _ _ R)|exact (PacketRoot.Generic.pointer_stable _ _ _ R)]. }
  pose proof (Room.missed files locate relocate V L i p u j q D c how d a s cfg F ys Event Packet Fits) as Room.
  split; [exact Called|]. split; [exact Account|]. split; [exact (PointerMiss.activation files V j d a ys s Target Law Room Packet)|].
  split; [exact (Honesty i j q D d child F thread bound Honest Pc (or_intror Reg) Called)|]. split.
  - change (line_at (addr B) (SelectReturn.caller_pc (call_machine a)) = None). rewrite Ret,Cont. exact (Outside j Ne).
  - split.
    + split; [exact (eq_trans Lim Limit)|]. intros x H. pose proof (metadata_intact _ _ _ _ _ _ _ State x (ViewTransport.meta V D j i x H)) as Meta.
      rewrite Base in Meta. specialize (Keep x (ViewTransport.meta V D j i x H)). unfold child. cbn [BufferedOrigin.with_arguments call_machine]. destruct Keep,Meta. split;congruence.
    + split; [exact (DirectGrants.down _ _ _ Frame Lim TLS Low Less Align)|].
      assert (Buf : BufferedOrigin.buffered child = true).
      { unfold child,BufferedOrigin.buffered,BufferEntry.buffer. cbn [BufferedOrigin.with_arguments call_function call_label]. now rewrite Label,String.eqb_refl,Bool.orb_true_r. }
      unfold BufferedOrigin.lender at 1 3. rewrite Buf. split.
      * intros v m Hist K ro arr Heap Auth x Range. apply (Space v m Hist K ro arr Heap Auth x).
        unfold PacketRoot.stack_end in *. rewrite StackWindow.machine_of_lender.
        destruct (PacketRoot.adapter (BufferedOrigin.lender c)), (PacketRoot.adapter (PacketTransfer.physical child));
          change (limit (call_machine a) - stack_slack <= x < stack (call_machine a) + 8 + 8 * 0) in Range; lia.
      * split; [|split; [|exact Roots]; unfold child,PacketRoot.adapter; cbn [BufferedOrigin.with_arguments call_function]; rewrite Fixed;discriminate].
        intros v Full x Range. change (stack (call_machine a)+8 <= x < stack (call_machine a)+8+8*0) in Range. lia.
Qed.

(** We need the sender's contract only for this invocation. The
    destination check supplies the adapter and its stack bound for the
    arguments that the machine actually sent. *)
Lemma activate_with i p u j q D c how d child bound receive :
  reached i D c how -> sends i D c how ->
  GenericMiss.miss_roots files locate relocate V L extra i p u j q D c how d child bound receive ->
  child_account files V L first extra j child bound -> BufferedOrigin.fixed_buffer child = true ->
  (forall a s cfg F ys words,
    GenericMiss.generic_entry_roots files locate relocate V L extra i p u j q D c how d a s cfg F ->
    indirect_call_conv (call_function a) (site_result s) (site_args s) (call_arguments a) = Some (Converted ys words) ->
    variadic_func (call_function a) = false -> child = BufferedOrigin.with_arguments a ys ->
    FixedActivation.target (active_world V j d) (files j) child /\ Room.fits (program (files j)) (call_function a) (site_args s) = true) ->
  seen j d child bound -> reached j d child bound.
Proof.
  intros Entry Ready (a & s & cfg & F & ys & words & fr & Ask & Conv & Eq & -> & Frame & _) Account On Dest Called.
  assert (Fixed : variadic_func (call_function a) = false).
  { rewrite Eq in On. unfold BufferedOrigin.fixed_buffer, BufferEntry.buffer, PacketRoot.adapter in On.
    cbn [BufferedOrigin.with_arguments call_function call_label] in On.
    unfold BufferEntry.label, Abi.public_object in On. cbv zeta in On.
    destruct (Abi.adapter_return _); [|discriminate]. destruct (variadic_func (call_function a)); [|reflexivity].
    cbn in On. destruct (String.eqb _ _); discriminate. }
  rewrite Fixed in Eq. destruct (Dest _ _ _ _ _ _ Ask Conv Fixed Eq) as [Target Fits]. subst child.
  exact (packet_with i j D d c how p u q a s cfg F ys words fr Entry Ready Ask Fixed Conv Frame Account Called Target Fits).
Qed.
End History.
Definition packet := @packet_with None Runtime.
Definition activate := @activate_with None Runtime.

(** The current image check supplies both facts without a new row. *)
Lemma checked (library : id -> LibraryOffer.manifest) provide marks (arms : JointFamilies.tests count)
    i p u j q D c how d child bound receive :
  PointerPlan.named_only (JointFamilies.local arms) ->
  Joint.checked_with raw units V providers locate relocate library provide marks (JointFamilies.dyn arms) (JointFamilies.local arms) = true ->
  Indirect.requires_roots raw locate V providers extra marks (JointFamilies.abort arms) (JointFamilies.ptr arms) ->
  entry i D c how -> GenericMiss.miss_roots files locate relocate V L extra i p u j q D c how d child bound receive ->
  child_account files V L first extra j child bound -> BufferedOrigin.fixed_buffer child = true ->
  called j d child bound -> entry j d child bound.
Proof.
  intros Local Pass Need Entry Event Account On.
  pose proof (PointerBinding.ordinary (extra:=extra) raw units V providers locate relocate library provide marks
    (JointFamilies.ptr arms) (JointFamilies.local arms) (JointFamilies.abort arms) Local Pass Need start first i D c how (proj1 Entry)) as Binding.
  refine (activate _ _ _ _ _ _ _ _ _ _ _ _ Entry
    (or_introl (PointerChild.sender_for raw locate units relocate V providers start first _ _ _ _ Binding Entry)) Event Account On _).
  intros a s cfg F ys words Ask Conv _ Eq. pose proof Entry as (_ & _ & _ & Honest & _).
  rewrite Eq. exact (proj2 (PointerDestination.destination (extra:=extra) raw units V providers locate relocate library provide marks
    (JointFamilies.ptr arms) (JointFamilies.local arms) (JointFamilies.abort arms) Local Pass Need i p u j q D c how d a s cfg F ys
    Ask Honest (FromMiss.enough _ _ _ _ _ _ Conv))).
Qed.
End Image.
