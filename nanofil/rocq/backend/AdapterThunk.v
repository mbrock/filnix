(** A library [[thunk]] saves the caller's registers and checks the
    function object's signature. The fast path calls the address in
    that object and returns through the thunk's epilogue. *)
From Backend Require Import SelectFragment SelectImportSegment SelectOutsideForm ImageLibrary SelectRoutes SelectTrack Amd64LoopGuard SelectJump SelectReturn SelectInvoke SelectImportResume.
From Backend Require SelectSignatures SelectLocalState SelectLocalPrefix SelectMixedCaller RootSegment ImageLibraryLines AdapterExit.
From Backend Require AdapterFast BufferedPaid SendCut AdapterStack AdapterFreeSetup AdapterReceipt RootLibraryTransmit.
From Stdlib Require Import String List ZArith Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Memory Amd64Flow
  Amd64File Amd64Procedure Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation Gimso
  SelectRep SelectStack SelectCall SelectDriver SelectRuntime SelectRetained SelectLiveness SelectEntry SelectInv
  SelectLocal SelectFramed SelectProjection SelectContext SelectFramedSafety OpenIR OpenLocated OpenReplay
  SelectImport SelectImportResult SelectImportRoots SelectImportEntry SelectStubRoots SelectStubLive SelectIndirectLink.
From Backend Require SelectSuspended SelectCrossCaller SelectCrossMap SelectMapOrigin SelectRelease SelectHomes.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require RootProtect RootSaved PacketRoot ProviderRoot ImageOrigin RootTrace RootScan ColdOrigin RootPush.
From Backend Require Import SelectRouting SelectImportLane SelectImportPacket SelectReservation SelectRelease SelectResult.
From Backend Require RootKind RootCarry RootProtect RootDelivery ImageRedirectPacket SelectImportSegment History.
From Backend Require Import SelectMixed SelectMixedWire SelectPacket SelectWire SelectImportRun.
From Backend Require RootCut Ledger RootRecovery BufferedOrigin SelectIndirectExit.
From Backend Require Import SelectTerms SelectCrossEdge FunctionImage Amd64AuditDecode Amd64AuditTransfer Amd64Step Amd64ProcedureLoop SelectFile.
From Backend Require Joint JointInvariant JointFamilies NextChoice ImageViews DirectManifest LibraryOffer LibraryMixed
  LibraryGeneric LibraryChoice ImageRedirect SelectOutsideForm Redirect DeliveryDesign DeliveryGrant CallerCut AdapterCases
  SelectRun BufferEntry ImagePolicy ColdLinked ColdProduce.
Local Open Scope string_scope.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Image.
Context {count : nat}.
Context {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable providers : list (name * id).
Let provider := DirectManifest.owner providers.
Let files := NextChoice.image raw provider V.
Let L := NextChoice.links files provider.
Variable i : id.
Variable D : SelectRuntime.footprint.
Variable c : function_call.
Let A := files i.
Let w := ImageViews.active_world V i D.
Let md := program A.
Let ge := env A.
Let sy := Abi.module_symbols md.
Let lo := layout_of md.
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable marks : id -> bool.
Variable startFile : id.
Variable first : function_call.
Variable Linker : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let linked := LinkedIR.E_link_roots extra L.
(** On a successful call the provider must give one delivery whose
    memory also preserves the atomic entries of unmodified globals.
    A stopped helper owes no such memory. *)
Definition reply_for kind x := forall site b xs m k v F thread childD y,
  let inner := SelectImport.invoke b xs m v k in
  SelectSignatures.grant (extra:=extra) raw locate units relocate V providers library marks i D c BufferedOrigin.ordinary x kind site ->
  DeliveryDesign.entry w (addr A) ge (LibraryChoice.named library i (site_name site)) md c BufferedOrigin.ordinary site b xs m k v F ->
  registered_at w thread inner F childD -> call_helper (rt A) (symbol_name b) v = Some y ->
  exists o t, LibraryOffer.delivery F (rebind w childD) inner k y o t /\ ColdProduce.leaf extra ge site xs m o t.
Definition reply := reply_for Joint.thunk.

Variable evidence : @SendCut.evidence count.
Hypothesis Gates : SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks startFile first.
Hypothesis Entry : JointInvariant.entry (extra:=extra) raw locate units relocate V providers startFile first i D c BufferedOrigin.ordinary.
Variable os : list (list (list line)).
Variable a : addresses (rt A) (output_lines os).
Variable mode : routing a.
Hypothesis Listing : A = File md (output_lines os) (rt A) a ge (table A).
Hypothesis Policy : policy_of mode = policy_of (SendCut.mode (extra:=extra) raw V providers (JointFamilies.ptr arms) locate units relocate startFile first evidence Linker Services i D BufferedOrigin.ordinary).
Hypothesis Runtime : JointFamilies.Thunk (extra:=extra) raw locate units relocate V providers library marks startFile first Linker Services (JointFamilies.ptr arms).
Variable root : function_call.
Section Effect.
Variable E : OpenIR.effect.
Hypothesis Leaf : LinkedIR.includes (ColdLinked.framed extra L) E.

(** A step to the next instruction identifies the successful helper
    call. We choose the delivery and its history together, before
    restoring registers or charging the call to the ledger. *)
Lemma delivered x site b xs m k v F thread childD y h fast dst :
  let inner := SelectImport.invoke b xs m v k in
  E = linked \/ reply x ->
  SelectSignatures.grant (extra:=extra) raw locate units relocate V providers library marks i D c BufferedOrigin.ordinary x Joint.thunk site ->
  DeliveryDesign.entry w a ge (LibraryChoice.named library i (site_name site)) md c BufferedOrigin.ordinary site b xs m k v F ->
  registered_at w thread inner F childD -> L ge (site_name site) = None ->
  accessible S64 (get_reg S64 RSI v) v = true -> word_at v (get_reg S64 RSI v) = dst ->
  external_at (addr A) dst = Some (symbol_name b) -> entry_for (addr A) dst (symbol_name b) ->
  file_step (addr A) h fast fast_line v = Some (Amd64File.Go (S fast),y) ->
  DeliveryDesign.receive (extra:=extra) w ge site xs m F childD inner k y ->
  exists o t, LibraryOffer.delivery F (rebind w childD) inner k y o t /\ E_roots extra ge site xs m o t /\ E ge site xs m o t.
Proof.
  intros inner Support Grant Call Reg Lookup Access Word Ext Key Go Old.
  destruct Support as [Eq|Fresh].
  - destruct Old as (o & t & Delivery & Safe). exists o,t. split; [exact Delivery|]. split; [exact Safe|].
    rewrite Eq. exists O. exact (conj Lookup Safe).
  - assert (Returned : call_helper (rt A) (symbol_name b) v = Some y).
    { destruct Key as (No & key & Hit & Report & Ne & _). rewrite Ext in Hit. injection Hit as <-.
      assert (BaseAddr : effective_address (mkAddress RSI 0) v = get_reg S64 RSI v).
      { unfold effective_address. cbn [address_base address_displacement]. rewrite Z.add_0_r. apply wrap_small,get_reg_range. }
      unfold word_at in Word. rewrite (indirect_external (addr A) h fast fast_line (mkAddress RSI 0) v
        (symbol_name b) eq_refl ltac:(now rewrite BaseAddr) ltac:(now rewrite BaseAddr,Word)
        ltac:(now rewrite BaseAddr,Word)),Report in Go.
      apply String.eqb_neq in Ne. rewrite Ne in Go. unfold helper_result in Go.
      destruct (call_helper _ _ _) as [z|]; [congruence|].
      unfold without_return,runtime_stop in Go. destruct (helper_stop _ _ _); [discriminate|].
      destruct (helper_resume _ _ _); discriminate. }
    specialize (Fresh site b xs m k v F thread childD y Grant). cbn zeta in Fresh.
    rewrite Listing in Fresh.
    destruct (Fresh Call Reg Returned) as (o & t & Delivery & Safe).
    exists o,t. split; [exact Delivery|]. split; [exact (proj1 Safe)|]. apply Leaf. exists O.
    cbn [ColdLinked.depth]. rewrite Lookup. exact Safe.
Qed.
Local Abbreviation result := (AdapterExit.checked E w ge).
Local Abbreviation local_result := (AdapterExit.local E w ge).
Local Open Scope list_scope.
Local Abbreviation target := SelectOutsideForm.target.
Local Abbreviation out := SelectOutsideForm.out.
Local Abbreviation straight := SelectImportSegment.straight.
Theorem segment_by x (Support : E = linked \/ reply x) s u pc f st locals label lead rest j cs m fuel pl rc d n sig args xs zs start exit :
  let code := output_lines os in let base := call_machine c in let cut := cuts os md in
  let res := binding_of rc d in let call := mkCallSite label res n args rest j in
  let body := Call res (Global n) args :: rest in
  let initial := mkLConfig (mkLFrame f st locals None (Exec label (lead ++ body) j)) cs m fuel in
  let l := mkLConfig (mkLFrame f st locals None (Exec label body j)) cs m fuel in
  let lf := mkLFrame f st locals None (Exec label rest j) in let ws := Abi.fast_args args in
  let pop := import_pop args in let lines := SelectMixedCaller.invoke rc ws (target n sig) in
  let resume := SelectCall.continuation false (pc + List.length (SelectMixedCaller.setup rc ws))%nat in
  let moves := release pop ++ rfast_result rc Registers (channels_of d) in let last := (resume + List.length moves)%nat in
  let setup := SelectOutsideForm.setup n sig args in let fast := (start + List.length setup)%nat in
  let R := fun lw cap => forall K ro, active_demands w md c initial u K ro -> home_lower w K m ro u lw cap in
  let run := run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo cut (AdapterCases.either E w md os a ge mode c) c in
  honest w (rt A) -> PacketRoot.adapter c = true ->
  SelectSignatures.grant (extra:=extra) raw locate units relocate V providers library marks i D c BufferedOrigin.ordinary x Joint.thunk call ->
  provider n = None -> LibraryMixed.runtime raw V providers locate relocate library i n sig res args = true ->
  CallerCut.cut (extra:=extra) raw V providers i D BufferedOrigin.ordinary c l call xs -> outside_name md n ->
  RootDelivery.indexed_with w md os a ge root true E mode c initial pc u -> active_frame w md os a root s initial u ->
  fuel < 0 -> Fuse.prepared_insts lead = [] -> In (IFunc f) md -> SelectSuspended.call_suffix lf ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  rc_framed rc = true -> SelectRep.depth rc mod 16 = 0 -> (local_objects f = [] -> locals = []) ->
  home_of (lo_place lo f) rc d -> mixed rc s u (view (lo_place lo f) st) R args xs zs -> import_room args = true ->
  label_pc code (getter_symbol (name_text n)) = None -> label_pc code (target n sig) = Some start ->
  label_pc code (out n sig) = Some exit -> straight md os start setup ->
  straight md os fast [fast_line;ins0 "jmp" [sym (out n sig)]] -> straight md os exit SelectThunkExit.epilogue ->
  resume = (pc + List.length lines)%nat -> placed_at code pc lines ->
  (forall i, (pc < i < resume)%nat -> cut i = false) -> straight md os resume moves ->
  ordinary_cut os md last -> (forall m st, exists y, SelectDriver.site os md y (resume_at l call m st) last) ->
  run false initial pc u.
Proof.
  intros code base cut res call body initial l lf ws pop lines resume moves last setup fast R run Honest test Grant Miss Checked Caller Outside
    Inv State Neg Skip Member Suffix Plan Ctx Framed Depth Names Home Mixed Room Getter Target Label [Setup Clear] [Pair Quiet] End Len Here Inside Tail Cut Next.
  destruct (LibraryMixed.checked_runtime raw units V providers locate relocate library i n sig res args Miss Checked)
    as (r & Spec & _ & _ & _ & Find & Global & Free & Tag & Sig & Ret & Params & Object & _ & Symbol & Away & Ext & Key & _ & NoOverride & NoBound & _).
  assert (Lookup : L ge n = None) by (unfold L,NextChoice.links; rewrite Miss; now destruct (find_fn _ _)).
  set (b := LibraryGeneric.binding_for ge n r (LibraryMixed.key n r)).
  destruct (AdapterFast.binding ge call r Params Ret) as (Types & Result & _).
  change (map fst (fn_params (callee b)) = map arg_class args) in Types.
  assert (LocalCall : stays_on mode lines).
  { apply ImageLibraryLines.caller. intro v. unfold stays. rewrite Policy.
    refine (direct_here files locate i units relocate (target n sig) start v Linker NoOverride NoBound _ _); fold A; rewrite Listing; [exact Target|].
    pose proof (Setup O _ eq_refl) as First. rewrite Nat.add_0_r in First. change (start < List.length (output_lines os))%nat. apply nth_error_Some. congruence. }
  assert (LocalSetup : stays_on mode setup).
  { apply ImageLibraryLines.setup_here. intro v. unfold stays. rewrite Policy.
    refine (getter_here files locate i units relocate n _ v Linker _ Symbol Away). fold A. rewrite Listing. exact Getter. }
  pose proof (proj1 Inv) as [Facts _ _ Program _ _ Back Anchor _ _ _ Live Bank].
  pose proof (RootCarry.setup _ _ _ _ _ _ test _ Facts Anchor) as Ready.
  pose proof (RootSaved.ready _ _ _ _ Ready) as G.
  destruct (RootCarry.lookup _ _ _ _ _ _ test _ Anchor) as (apc & PC0 & Found).
  assert (Lookup0 : line_at a (caller_pc (call_machine root)) = Some apc) by now rewrite PC0.
  unfold RootKind.anchor in Anchor. rewrite test in Anchor.
  destruct Anchor as (p0 & i0 & pc0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Survive & _).
  unfold ImageOrigin.backed,ImageOrigin.lent in Back. rewrite test in Back. change (PacketRoot.backed c u) in Back.
  pose proof (RootSaved.root _ _ _ _ Ready) as Root. pose proof (ProviderRoot.below _ _ Root) as Less.
  pose proof Root as (_ & (_ & _ & _ & _ & T0 & L0 & _) & _). fold base in Less,T0,L0.
  destruct (RootSaved.limits _ _ _ _ Ready) as (Low & Apart & _). fold base in Low,Apart.
  set (rel := AdapterCases.either E w md os a ge mode c).
  refine (RootLibraryTransmit.transmit_by w md os a ge c root E true result rel test mode local_result s u pc f st locals label lead rest j cs m fuel pl rc d n (target n sig) args xs zs start
    LocalCall Honest Inv State Neg Skip Member Suffix Plan Ctx Framed Depth Room Mixed Target Len Here Inside (proj1 Tail) _).
  intros ls entry K ro arrays links Reach Replay Address NZ Sep Frame Saved SP Base Range Aligned Map Bytes Roots Active Current Packet Old New Slots Scan Lock Child Parents Linked Frames All.
  pose proof (local_locations ge lo [] f st locals cs label lead body j m fuel Skip) as Loc.
  pose proof (extend_run _ _ _ _ _ _ (proj1 (proj2 Inv)) (OpenLocated.lift_run _ _ _ _ _ (local_run _ _ _ _ _ Loc))) as Actual.
  unfold SelectLocalState.live,SelectLocalState.used_to in Live. cbn [initial lc_frame lf_at SelectLocalState.remaining] in Live.
  rewrite (SelectFragment.skip_declarations _ _ Skip) in Live.
  fold pop in SP. fold l cut.
  destruct (chain_bounds _ _ _ _ _ _ Child) as (High & Limit & Thread).
  assert (MapEntry : PacketRoot.backed c entry) by (unfold PacketRoot.backed; now rewrite Map).
  pose proof (AdapterFreeSetup.setup_run c w md a root lo l args n (prefix_name n sig ++ ".fail")%string sig (prefix_name n sig ++ ".generic")%string
    (prefix_name n sig) _ zs entry m Honest Ready (PacketRoot.Generic.initial_import _ _ _ G n Outside) Getter Object (history_at _ _ _ _ _ _ _ _ New)
    Thread Limit ltac:(lia) (mixed_fit _ _ _ _ _ _ _ _ Mixed) Packet ltac:(lia) ltac:(lia) Aligned Room ltac:(lia)
    ltac:(intros p P Q; apply (RootScan.stack_word _ _ _ _ _ G MapEntry); fold base; lia)) as Trace.
  assert (Positive : (0 < List.length setup)%nat) by apply Nat.lt_0_succ.
  assert (Run : fragment result a root ge lo (fun dst here v => dst = None /\ here = l /\ run (cut fast) l fast v) setup start l entry).
  { refine (SelectSpill.trace_fragment a root lo l ge start setup entry _ _ ltac:(discriminate) Trace _).
    intros v (MapV & SameV & Hist & Lower & Access & Word & Push & Space & Passed). exists l. split; [apply rt_refl|].
    split; [reflexivity|]. split; [reflexivity|].
    set (k := address_of a (S fast)). set (child := push_address v k).
    destruct (Passed k) as (Saves & Size & Al & Map' & Same & TLS & Lim & Sent). fold child in Saves,Size,Al,Map',Same,TLS,Lim,Sent.
    pose proof (proj1 (import_inputs _ _ _ _ _ _ _ _ _ Mixed Types)) as Nonneg.
    destruct (import_bounds args _ _ _ _ Room Nonneg (proj1 Range) SP Size) as (Floor & Min & Max & Budget).
    fold pop in Size,Nonneg,Max,Budget. pose proof (import_alloc_nonnegative args) as Alloc.
    destruct (placed_split _ fast [fast_line] [ins0 "jmp" [sym (out n sig)]] Pair) as [At Jump].
    rewrite Nat.add_1_r in Jump. specialize (At 0%nat _ eq_refl). rewrite Nat.add_0_r in At.
    assert (InRange : (S fast < List.length code)%nat).
    { pose proof (Jump O _ eq_refl) as J. rewrite Nat.add_0_r in J. unfold code. apply nth_error_Some. congruence. }
    destruct (AdapterStack.protect w md os a ge c root l call b pl rc s u ls K ro arrays entry child k args xs zs (lc_frame initial)
      Program Ready Survive Honest Reach Replay Frame MapEntry Member Plan Ctx Framed NZ Saved Old Scan Child Parents Linked New Lock All
      (direct_at l call eq_refl) Live Roots Frames ltac:(lia) Bytes ltac:(fold base; split; [rewrite <- L0;exact Min|lia]) Al Max (saved_address a v _ InRange) Map' Same TLS Lim Types Sent eq_refl
      ltac:(eapply transfer_mixed; [exact Mixed|]; intros lw cap H J Demand; now apply H) Active)
      as (Heap & Head & Chain & FreeLoan & ChildLinks & Valid & Origin & Enter & thread & Reg).
    set (inner := SelectImport.invoke b xs m v k).
    set (F := SelectContext.Context base (ImageOrigin.lent c) k links (local_projection md (waiting_calls l call) links m base child) K ro arrays (SelectRep.args_of (callee b))).
    set (childD := snapshot md (waiting_calls l call) links c inner (registered_frame w) (SelectRep.lent inner) K).
    pose proof (proj1 (linked_functions _ _ Honest _ _ Lower)) as Addr.
    assert (Call : DeliveryDesign.entry w a ge (LibraryChoice.named library i n) md c BufferedOrigin.ordinary call b xs m k v F).
    { pose proof (AdapterFast.entry raw V providers i D c library call r xs m k v F Spec ltac:(rewrite Tag;exact Sig) Params Ret
        ltac:(rewrite Tag;exact Object) Ext Key (or_intror (conj Lower (conj Addr (conj Access Word)))) (conj Find (conj Global Free)) eq_refl
        ltac:(change (limit child <= stack child + 2 * pop + import_alloc args + 40);lia) eq_refl Valid Enter Origin) as H.
      fold provider files A in H. rewrite Listing in H. exact H. }
    specialize (Runtime i D c BufferedOrigin.ordinary x call b xs m fast v F thread childD Grant).
    cbn zeta in Runtime. fold provider files A in Runtime. rewrite Listing in Runtime.
    destruct (Runtime Call Reg Access (ex_intro _ r (conj Spec Word))) as (_ & _ & Stay & Step).
    assert (StepEq : forall h, file_step (addr A) h fast fast_line v = file_step a h fast fast_line v).
    { intro h. exact (f_equal (fun B => file_step (addr B) h fast fast_line v) Listing). }
    fold provider files A in Step.
    unfold run. fold cut in Quiet. rewrite Quiet by (cbn; lia).
    eapply SelectRouting.routed_line; [exact At|unfold stays; rewrite Policy;exact Stay| |].
    { exists (Extra (Indirect (mkAddress RSI 0))). split; [reflexivity|]. intros p z rights [Read|[_ Write]].
      - injection Read as <- <- <-. right. left. right. right. right. split; [reflexivity|]. split; [reflexivity|].
        exists n,(get_reg S64 RSI v - 16). split; [exact Addr|]. right. right. left. cbn [access_address].
        unfold effective_address. cbn [address_base address_displacement]. rewrite Z.add_0_r,wrap_small by apply get_reg_range. lia.
      - change (Some (wrap S64 (stack v - 8),8,Syntax.Write) = Some (p,z,rights)) in Write.
        pose proof (get_reg_range S64 RSP v) as Span. fold (stack v) in Span. rewrite wrap_small in Write by lia.
        injection Write as <- <- <-. left. left. pose proof (pushed_stack v k Space) as SPV. fold child in SPV. fold base. intuition lia. }
    intro h. specialize (Step h). rewrite StepEq in Step. destruct Step as [(y & Go & RawReply)|(reason & Halt & Stop)].
    2: { change (file_step a h fast fast_line v = Some (Amd64File.Halt (RuntimeStop (symbol_name b) reason),v)) in Halt. unfold fast_line,ins in Halt. rewrite Halt. now left. }
    change (file_step a h fast fast_line v = Some (Amd64File.Go (S fast),y)) in Go.
    destruct (delivered x call b xs m k v F thread childD y h fast _ Support Grant Call Reg Lookup Access Word Ext Key
      (eq_trans (StepEq h) Go) RawReply) as (o & t & Delivery & Safe & Effect).
    unfold fast_line,ins in Go. rewrite Go.
    exists l. split; [apply rt_refl|]. rewrite Quiet by (cbn;lia).
    refine (RootSegment.placed_local mode c ge lo cut rel _ (S (S fast)) l _ [ins0 "jmp" [sym (out n sig)]] (S fast) l y
      ltac:(intros line [<-|[]] u'; apply ordinary_here; discriminate) (rt_refl _ _ _) Jump ltac:(cbn;lia) ltac:(intros;lia)
      (RootSegment.adapter_fragment local_result c root a ge lo _ _ _ _ _ apc Root Lookup0
        (jump_line a root ge lo (fun dst mid z => dst = Some (Named (out n sig)) /\ mid = l /\ z = y) _ _ _ _ l (ex_intro _ exit Label) (rt_refl _ _ _) (conj eq_refl (conj eq_refl eq_refl))))).
    intros dst mid z j' _ (-> & -> & ->) To. change (label_pc code (out n sig) = Some j') in To. rewrite Label in To. injection To as <-.
    destruct (BufferedPaid.receive (extra:=extra) raw locate units relocate V providers i D c BufferedOrigin.ordinary library provide marks startFile first l call xs o t
      Gates Entry Caller Member Lookup (conj Find (conj Global Free)) Safe) as ([_ Boundary] & Paid & Scope & Balance & Pending).
    assert (Accepted : LinkedIR.accepted E ge call xs m o t) by exact (conj Effect Boundary).
    destruct Delivery as (K' & ro' & arrays' & _ & (_ & _ & BP & Regs & Top) & Links & (Words & Ptr) & Heap' & Lock' & Back' & Limit' & Slots' & Held).
    assert (Kind : fn_ret (callee b) = type_of rc d).
    { change (fn_ret (callee b) = Abi.result_ret res) in Result. rewrite Result. unfold res. destruct d as [[[dst|]|dst]|p dst|x1 x2]; reflexivity. }
    change (FileCall.returned_words K' ro' t inner k y o) in Words. unfold FileCall.returned_words in Words.
    change (call_function inner) with (callee b) in Words. rewrite Kind in Words.
    assert (Registers : FileCall.registers K' ro' t (type_of rc d) k y o).
    { destruct d as [[[dst|]|dst]|p dst|x1 x2]; cbn [type_of result_type destination_type] in Words |- *;
        try destruct (temp_is_w rc dst); exact Words. }
    assert (Mapped : PacketRoot.backed c y).
    { intros z Z. apply Back'. change (ImageOrigin.lent c z). unfold ImageOrigin.lent. now rewrite test. }
    assert (Control : SelectInv.frame_ready l) by (split; [reflexivity|]; split; [exact Names|]; split; [exact Neg|intros;discriminate]).
    assert (Site : external_site ge (config_of lo l) call) by (split; [reflexivity|]; split; [reflexivity|]; split; [exact Find|now split]).
    pose proof (AdapterReceipt.restore_delivery (OutsideStep:=E) (result:=result) w md os a ge c root l call b xs o t v entry s u pl rc ls K ro arrays d k resume
      y y (SelectRep.lent inner) K' ro' arrays' Program Ready ChildLinks Reach Replay Control Balance Live Scope Pending Site
      (mixed_values _ _ _ _ _ _ _ _ _ Mixed) Accepted Plan Ctx Framed NZ Home eq_refl Frame Back Saved (eq_trans SP Base)
      ltac:(change (0 <= pop <= stack_slack - 16); unfold import_room in Room; apply Z.leb_le in Room; fold pop in Room; lia) Saves (eq_trans TLS T0) Head Chain Frames Heap (linked_origins _ _ Honest) FreeLoan Valid
      eq_refl eq_refl BP Regs Top Links (or_introl Registers) ltac:(intros p Eq;subst o;exact Ptr) Heap' Lock' Mapped Limit' Slots' Held) as Receipt.
    refine (AdapterReceipt.leave (E:=E) local_result w md os a ge c root mode s rc d pop resume l call exit y initial pc u t entry child test (proj1 Inv) Actual (proj2 (proj2 Inv)) Paid _ Tail Cut Next End ltac:(lia) ltac:(lia) Address Receipt).
    intros z Z. unfold RootSaved.window in Z. fold base in Z. rewrite Same; [apply Bytes;lia|lia]. }
  fold cut in Clear. rewrite Clear by lia.
  refine (RootSegment.placed_local (OutsideStep:=E) mode c ge lo cut rel _ fast l _ setup start l entry
    LocalSetup (rt_refl _ _ _) Setup eq_refl ltac:(intros; apply Clear; unfold fast in *; lia)
    (RootSegment.adapter_fragment local_result c root a ge lo _ _ _ _ _ apc Root Lookup0 Run)).
  intros dst mid v j' _ (-> & -> & Done) To. change (j' = fast) in To. now subst j'.
Qed.
End Effect.
Definition segment x := segment_by linked (ColdLinked.linked extra L) x (or_introl eq_refl).
End Image.
End PrivateRoots.
