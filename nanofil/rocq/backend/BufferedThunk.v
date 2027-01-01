(** A library [[thunk]] saves the caller's registers and checks the
    function object's signature. The fast path calls the address in
    that object and returns through the thunk's epilogue. *)
From Backend Require BufferedFastFrame BufferedBase BufferedFrame BufferedScan BufferedSegment
  FixedSender BufferedOrigin BufferedInvoke BufferedEntryFast BufferedPaid BufferedReceipt
  BufferedFreeSetup BufferedLibraryTransmit SelectSignatures SelectLocalState SelectMixedCaller
  RootSegment ImageLibraryLines AdapterFast SelectSuspended SelectRelease PacketRoot SelectImportSegment
  Joint JointInvariant JointFamilies NextChoice ImageViews DirectManifest LibraryOffer LibraryMixed
  LibraryGeneric LibraryChoice SelectOutsideForm DeliveryDesign CallerCut BufferEntry.
From Backend Require Import SelectFragment SelectImportSegment SelectOutsideForm ImageLibrary SelectRoutes SelectTrack Amd64LoopGuard SelectJump SelectReturn SelectInvoke SelectImportResume.
From Stdlib Require Import String List ZArith Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Memory Amd64Flow
  Amd64File Amd64Procedure Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation Gimso
  SelectRep SelectStack SelectCall SelectDriver SelectRuntime SelectRetained SelectLiveness SelectEntry SelectInv
  SelectLocal SelectFramed SelectProjection SelectContext SelectFramedSafety OpenIR OpenLocated OpenReplay
  SelectImport SelectImportResult SelectImportRoots SelectImportEntry SelectStubRoots SelectStubLive SelectIndirectLink.
From Backend Require SendCut BufferedHistory BufferedAccess BufferedRegister BufferedSplitDelivery History.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require Import SelectRouting SelectImportLane SelectImportPacket SelectReservation SelectRelease SelectResult.
From Backend Require Import SelectMixed SelectMixedWire SelectPacket SelectWire SelectImportRun.
From Backend Require Import SelectTerms SelectCrossEdge FunctionImage Amd64AuditDecode Amd64AuditTransfer Amd64Step Amd64ProcedureLoop SelectFile.
Local Open Scope string_scope.
From Backend Require JointPolicy ColdRequest ColdReply ColdReplyThunk ColdLinked.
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
Variable how : BufferedOrigin.binding.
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
Variable evidence : @SendCut.evidence count.
Variable Linker : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Section Loaded.
Context {loader : option ColdRequest.snapshot}.
Variable route : JointPolicy.policy raw locate relocate V providers i.
Variable E : OpenIR.effect.
Hypothesis Leaf : LinkedIR.includes (ColdLinked.framed extra L) E.
Hypothesis Replies : forall x, In x (items md) -> Joint.choose_route raw units V providers locate relocate library marks i x = Joint.thunk ->
  E = LinkedIR.E_link_roots extra L \/ ColdReply.reply (extra:=extra) raw locate units relocate V providers library marks i D c how Joint.thunk x.
Hypothesis Gates : SendCut.named_with (loader:=loader) (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks startFile first.
Hypothesis Entry : JointInvariant.entry_with (loader:=loader) (extra:=extra) raw locate units relocate V providers startFile first i D c how.
Variable os : list (list (list line)).
Variable a : addresses (rt A) (output_lines os).
Variable mode : routing a.
Hypothesis Listing : A = File md (output_lines os) (rt A) a ge (table A).
Hypothesis Policy : policy_of mode = policy_of (JointPolicy.mode (private:=extra) raw locate units relocate V providers i D how route Linker (Services i)).
Hypothesis Runtime : JointFamilies.Thunk (extra:=extra) raw locate units relocate V providers library marks startFile first Linker Services (JointFamilies.ptr arms).
Variable root : function_call.
Local Open Scope list_scope.
Local Abbreviation target := SelectOutsideForm.target.
Local Abbreviation out := SelectOutsideForm.out.
Local Abbreviation straight := SelectImportSegment.straight.
Section Transfer.
Variable result : FileCall.exit_contract.
Hypothesis local_result : SelectCall.local_exit result.
Variable rel : function_call -> lconfig -> nat -> machine -> Prop.
Variables path replay after : lconfig -> Prop.
Variable current : lconfig -> nat -> machine -> Prop.
Hypothesis TraceBody : BufferedLibraryTransmit.history w md os a ge c root current path replay.
Hypothesis Image : SendCut.image_with (loader:=loader) (extra:=extra) raw V providers locate units relocate startFile first.

(** The thunk uses the same machine instructions for both kinds of
    packet. The caller supplies the history at the call and decides
    which frame to resume after the result moves. *)
Theorem segment_at x (Reply : Joint.choose_route raw units V providers locate relocate library marks i x = Joint.thunk ->
    E = LinkedIR.E_link_roots extra L \/ ColdReply.reply (extra:=extra) raw locate units relocate V providers library marks i D c how Joint.thunk x)
    s u pc f st locals label lead rest j cs m fuel pl rc d n sig args xs zs start exit :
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
  let run := run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo cut rel c in
  honest w (rt A) -> BufferedRegister.bounded w c -> surviving base (call_machine root) ->
  SelectSignatures.grant (extra:=extra) raw locate units relocate V providers library marks i D c how x Joint.thunk call ->
  provider n = None -> LibraryMixed.runtime raw V providers locate relocate library i n sig res args = true ->
  CallerCut.cut (extra:=extra) raw V providers i D how c l call xs -> (imported w n = true /\ exists b, function_lower w n = Some b) ->
  current initial pc u -> SelectLocalState.live w md c initial u -> active_frame w md os a root s initial u ->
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
  (path l -> replay l -> BufferedHistory.history md ge l after /\ LocatedMemory.canonical_memory m) ->
  (forall entry child y o t,
    LinkedIR.accepted E ge call xs m o t -> History.paid w m t ->
    (forall z, BufferedFrame.window c root z -> bytes child z = bytes u z) ->
    24 <= stack entry -> limit (call_machine root) - stack_slack + 24 <= stack entry <= stack (call_machine root) ->
    line_at a (caller_pc entry) = Some resume ->
    SelectThunkExit.saved_words entry y /\ BufferedSplitDelivery.back_by after (OutsideStep:=E) (result:=result)
      w md os a ge c root s rc d pop resume l call (SelectThunkExit.unwind entry y) t child ->
    run (cut exit) l exit y) -> run false initial pc u.
Proof.
  intros code base cut res call body initial l lf ws pop lines resume moves last setup fast R run Honest Bounded Survive Grant Miss Checked Caller Imports
    Inv Live State Neg Skip Member Suffix Plan Ctx Framed Depth Names Home Mixed Room Getter Target Label [Setup Clear] [Pair Quiet] End Len Here Inside Tail Cut Next HistoryAt Finish.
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
  pose proof (TraceBody initial pc u Inv) as (Program & Ready & (apc & Lookup0) & Back & _).
  pose proof (BufferedAccess.public _ _ _ _ Ready) as G.
  pose proof Entry as (_ & _ & [Source _] & _).
  pose proof (BufferedAccess.private_root _ _ _ _ Ready) as Root. pose proof (proj1 Root) as Less.
  pose proof Root as (_ & _ & T0 & L0 & _). fold base in Less,T0,L0.
  destruct (BufferedAccess.limits _ _ _ G) as (Low & Apart & _). fold base in Low,Apart.
  refine (BufferedLibraryTransmit.transmit_access_effect E w md os a ge c root result rel TraceBody mode local_result s u pc f st locals label lead rest j cs m fuel pl rc d n (target n sig) args xs zs start
    LocalCall Honest Inv State Neg Skip Member Suffix Plan Ctx Framed Depth Room Mixed Target Len Here Inside (proj1 Tail) _).
  intros ls entry K ro arrays links Reach Replay Address NZ Sep Frame Saved SP Base Range Aligned Map Bytes Roots Active Current Packet Old New Slots Scan Lock Child Parents Linked Frames All.
  destruct (HistoryAt Reach Replay) as [History Canon].
  unfold SelectLocalState.live,SelectLocalState.used_to in Live. cbn [initial lc_frame lf_at SelectLocalState.remaining] in Live.
  rewrite (SelectFragment.skip_declarations _ _ Skip) in Live.
  fold pop in SP. fold l cut.
  destruct (chain_bounds _ _ _ _ _ _ Child) as (High & Limit & Thread).
  assert (MapEntry : FixedSender.backed c entry) by (unfold FixedSender.backed; now rewrite Map).
  pose proof (BufferedFreeSetup.setup_run c w md a root lo l args n (prefix_name n sig ++ ".fail")%string sig (prefix_name n sig ++ ".generic")%string
    (prefix_name n sig) _ zs entry m Honest Ready Imports Getter Object (history_at _ _ _ _ _ _ _ _ New)
    Thread Limit ltac:(lia) (mixed_fit _ _ _ _ _ _ _ _ Mixed) Packet ltac:(lia) ltac:(lia) Aligned Room ltac:(lia)
    ltac:(intros p P Q; apply (BufferedScan.stack_word_access _ _ _ _ _ G MapEntry); fold base; lia)) as Trace.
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
    destruct (BufferedFastFrame.protect w md os a ge c root l call b pl rc s u ls K ro arrays entry child k args xs zs (lc_frame initial)
      Program Source Ready Survive Honest Bounded Canon (BufferedHistory.regions _ _ _ _ History) Frame MapEntry Member Plan Ctx Framed NZ Saved Old Scan Child Parents Linked New Lock All
      (direct_at l call eq_refl) Live Roots Frames ltac:(lia) Bytes ltac:(fold base; split; [rewrite <- L0;exact Min|lia]) Al Max (saved_address a v _ InRange) Map' Same TLS Lim Types Sent eq_refl
      ltac:(eapply transfer_mixed; [exact Mixed|]; intros lw cap H J Demand; now apply H) Active)
      as (Heap & Head & Chain & FreeLoan & ChildLinks & Valid & Origin & Enter & thread & Reg).
    set (inner := SelectImport.invoke b xs m v k).
    set (F := SelectContext.Context base (BufferedOrigin.lent c) k links (local_projection md (waiting_calls l call) links m base child) K ro arrays (SelectRep.args_of (callee b))).
    set (childD := snapshot md (waiting_calls l call) links c inner (registered_frame w) (SelectRep.lent inner) K).
    pose proof (proj1 (linked_functions _ _ Honest _ _ Lower)) as Addr.
    assert (Call : DeliveryDesign.entry w a ge (LibraryChoice.named library i n) md c how call b xs m k v F).
    { pose proof (BufferedEntryFast.entry raw V providers i D c how library call r xs m k v F Spec ltac:(rewrite Tag;exact Sig) Params Ret
        ltac:(rewrite Tag;exact Object) Ext Key (or_intror (conj Lower (conj Addr (conj Access Word)))) (conj Find (conj Global Free)) eq_refl
        ltac:(change (limit child <= stack child + 2 * pop + import_alloc args + 40);lia) eq_refl Valid Enter Origin) as H.
      fold provider files A in H. rewrite Listing in H. exact H. }
    specialize (Runtime i D c how x call b xs m fast v F thread childD Grant).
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
    destruct (ColdReplyThunk.delivered (extra:=extra) raw locate units relocate V providers i D c how library marks os a Listing E Leaf
      x call b xs m k v F thread childD y h fast _ (Reply (proj1 Grant)) Grant Call Reg Lookup Access Word Ext Key
      (eq_trans (StepEq h) Go) RawReply) as (o & t & Delivery & Safe & Effect).
    change (file_step a h fast fast_line v = Some (Amd64File.Go (S fast),y)) in Go. unfold fast_line,ins in Go. rewrite Go.
    exists l. split; [apply rt_refl|]. rewrite Quiet by (cbn;lia).
    refine (RootSegment.placed_local mode c ge lo cut rel _ (S (S fast)) l _ [ins0 "jmp" [sym (out n sig)]] (S fast) l y
      ltac:(intros line [<-|[]] u'; apply ordinary_here; discriminate) (rt_refl _ _ _) Jump ltac:(cbn;lia) ltac:(intros;lia)
      (BufferedSegment.adapter_fragment local_result c root a ge lo _ _ _ _ _ apc Root Lookup0
        (jump_line a root ge lo (fun dst mid z => dst = Some (Named (out n sig)) /\ mid = l /\ z = y) _ _ _ _ l (ex_intro _ exit Label) (rt_refl _ _ _) (conj eq_refl (conj eq_refl eq_refl))))).
    intros dst mid z j' _ (-> & -> & ->) To. change (label_pc code (out n sig) = Some j') in To. rewrite Label in To. injection To as <-.
    destruct (BufferedPaid.receive_from_with (extra:=extra) raw locate units relocate V providers i D c how startFile first l call xs o t
      Image Entry Caller Member Lookup (conj Find (conj Global Free)) Safe) as (OldAccepted & Paid & Scope & Balance & Pending).
    assert (Accepted : LinkedIR.accepted E ge call xs m o t) by exact (conj Effect (proj2 OldAccepted)).
    destruct Delivery as (K' & ro' & arrays' & _ & (_ & _ & BP & Regs & Top) & Links & (Words & Ptr) & Heap' & Lock' & Back' & Limit' & Slots' & Held).
    assert (Kind : fn_ret (callee b) = type_of rc d).
    { change (fn_ret (callee b) = Abi.result_ret res) in Result. rewrite Result. unfold res. destruct d as [[[dst|]|dst]|p dst|x1 x2]; reflexivity. }
    change (FileCall.returned_words K' ro' t inner k y o) in Words. unfold FileCall.returned_words in Words.
    change (call_function inner) with (callee b) in Words. rewrite Kind in Words.
    assert (Registers : FileCall.registers K' ro' t (type_of rc d) k y o).
    { destruct d as [[[dst|]|dst]|p dst|x1 x2]; cbn [type_of result_type destination_type] in Words |- *;
        try destruct (temp_is_w rc dst); exact Words. }
    assert (Mapped : FixedSender.backed c y).
    { exact Back'. }
    assert (Control : SelectInv.frame_ready l) by (split; [reflexivity|]; split; [exact Names|]; split; [exact Neg|intros;discriminate]).
    assert (Site : external_site ge (config_of lo l) call) by (split; [reflexivity|]; split; [reflexivity|]; split; [exact Find|now split]).
    pose proof (BufferedReceipt.restore_by (OutsideStep:=E) (result:=result) after w md os a ge c root l call b xs o t v entry s u pl rc ls K ro arrays d k resume
      y y (SelectRep.lent inner) K' ro' arrays' Program Ready ChildLinks History Control Balance Live Scope Pending Site
      (mixed_values _ _ _ _ _ _ _ _ _ Mixed) Accepted Plan Ctx Framed NZ Home eq_refl Frame Back Saved (eq_trans SP Base)
      ltac:(change (0 <= pop <= stack_slack - 16); unfold import_room in Room; apply Z.leb_le in Room; fold pop in Room; lia) Saves (eq_trans TLS T0) Head Chain Frames Heap (linked_origins _ _ Honest) FreeLoan Valid
      eq_refl eq_refl BP Regs Top Links (or_introl Registers) ltac:(intros p Eq;subst o;exact Ptr) Heap' Lock' Mapped Limit' Slots' Held) as Receipt.
    refine (Finish entry child y o t Accepted Paid _ ltac:(lia) ltac:(lia) Address Receipt).
    intros z Z. unfold BufferedFrame.window in Z. fold base in Z. rewrite Same; [apply Bytes;lia|lia]. }
  fold cut in Clear. rewrite Clear by lia.
  refine (RootSegment.placed_local (OutsideStep:=E) mode c ge lo cut rel _ fast l _ setup start l entry
    LocalSetup (rt_refl _ _ _) Setup eq_refl ltac:(intros; apply Clear; unfold fast in *; lia)
    (BufferedSegment.adapter_fragment local_result c root a ge lo _ _ _ _ _ apc Root Lookup0 Run)).
  intros dst mid v j' _ (-> & -> & Done) To. change (j' = fast) in To. now subst j'.
Qed.
Definition segment_by_with x member := segment_at x (Replies x member).
End Transfer.
Local Abbreviation result := (BufferedBase.checked E w ge).
Local Abbreviation local_result := (BufferedBase.local E w ge).
Theorem segment_with x (X : In x (items md)) s u pc f st locals label lead rest j cs m fuel pl rc d n sig args xs zs start exit :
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
  let run := run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo cut (BufferedBase.either w md os a how E ge mode c) c in
  honest w (rt A) -> BufferedOrigin.buffered c = true ->
  SelectSignatures.grant (extra:=extra) raw locate units relocate V providers library marks i D c how x Joint.thunk call ->
  provider n = None -> LibraryMixed.runtime raw V providers locate relocate library i n sig res args = true ->
  CallerCut.cut (extra:=extra) raw V providers i D how c l call xs -> outside_name md n ->
  BufferedInvoke.indexed (how:=how) w md os a ge root E mode c initial pc u -> active_frame w md os a root s initial u ->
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
  pose proof (proj1 Inv) as [Facts _ _ Program _ _ Back Anchor _ _ _ Live Bank].
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ test Facts Anchor) as Ready.
  pose proof (BufferedBase.public _ _ _ _ Ready) as G.
  assert (Imports : imported w n = true /\ exists b, function_lower w n = Some b).
  { destruct (BufferedBase.cases _ _ _ G) as [Gen|(h & (Laws & _) & _)].
    - exact (PacketRoot.Generic.initial_import _ _ _ Gen n Outside).
    - exact (BufferedOrigin.imports _ _ _ Laws n Outside). }
  pose proof (local_locations ge lo [] f st locals cs label lead body j m fuel Skip) as Loc.
  pose proof (extend_run _ _ _ _ _ _ (proj1 (proj2 Inv)) (OpenLocated.lift_run _ _ _ _ _ (local_run _ _ _ _ _ Loc))) as Actual.
  refine (segment_by_with result local_result (BufferedBase.either w md os a how E ge mode c) _ _
    (fun next => open_reached LinkedIR.E_boundary md ge c next /\ open_replay LinkedIR.E_boundary md ge c next) _
    (BufferedLibraryTransmit.ordinary_effect (how:=how) E w md os a ge c root test mode)
    (SendCut.named_image_with raw V providers _ _ _ _ _ _ _ _ Gates)
    x X s u pc f st locals label lead rest j cs m fuel pl rc d n sig args xs zs start exit
    Honest (BufferedRegister.bounded_entry _ _ _ G) (BufferedBase.prior _ _ _ _ Ready) Grant Miss Checked Caller Imports
    Inv Live State Neg Skip Member Suffix Plan Ctx Framed Depth Names Home Mixed Room Getter Target Label
    (conj Setup Clear) (conj Pair Quiet) End Len Here Inside Tail Cut Next _ _).
  - intros Reach Replay. split.
    + exact (BufferedHistory.ordinary md ge c l Program (BufferedBase.member _ _ _ G) Reach Replay).
    + exact (BufferedFastFrame.ordinary_memory w md ge c how l Program Facts Reach).
  - intros entry child y o t Accepted Paid Same Low Range Address Receipt.
    exact (BufferedReceipt.leave (E:=E) local_result w md os a ge c root mode s rc d pop resume l call exit y initial pc u t entry child test (proj1 Inv) Actual (proj2 (proj2 Inv)) Paid Same Tail Cut Next End Low Range Address Receipt).
Qed.
End Loaded.
Let route := JointInvariant.policy_by (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers startFile first evidence i D.
Definition segment_by := @segment_by_with None route _ (ColdLinked.linked extra L) (fun _ _ _ => or_introl eq_refl).
Definition segment := @segment_with None route _ (ColdLinked.linked extra L) (fun _ _ _ => or_introl eq_refl).
End Image.
End PrivateRoots.
