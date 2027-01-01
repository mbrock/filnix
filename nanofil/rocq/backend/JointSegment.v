(** The caller and a compiled variadic function exchange arguments and
    results through the thread buffer. The [[thunk]] calls across files
    twice, once for the [[getter]] and once for the function itself. *)
From Stdlib Require Import List String Bool ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance ExternalMachine.
From Backend Require Import SelectCrossEdge FunctionImage ImageViews.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64AuditCompiler Amd64StaticUsesLines Amd64File Amd64Procedure Amd64Flow Amd64AllocatedHome
  Amd64ProcedureLoop Amd64LoopGuard Amd64Labels Located LocatedAllocation Gimso SelectRep SelectStack
  SelectDriver SelectCall SelectPacket SelectFile SelectRoutes SelectRetained SelectImportLane SelectReturn
  SelectInv SelectRuntime SelectImport SelectImportPacket SelectOutsideForm SelectResult SelectReservation
  SelectVariadicDepth SelectNamedSpan SelectInvoke SelectImportRun SelectImportSegment SelectFragment
  SelectImportEntry SelectImportExit SelectImportResult SelectStubRoots SelectThunkExit SelectIndirectLink
  SelectNamedRun OpenIR OpenLocated OpenReplay Amd64Layout SelectImportResume SelectImportRoots.
From Backend Require SelectSuspended SelectMixed SelectMixedCaller SelectTrace SelectNamedSend SelectThunkPacket
  SelectLibrary SelectLibraryFrame SelectLibrarySpan SelectLibraryMachine SelectContext SelectFramed SelectWire SelectLibraryLocals.
From Backend Require Import SelectRouting SelectTrack.
From Backend Require ReturnCut Lift ExitHistory LibraryTransmit LibraryCut SelectLibraryRun.
From Stdlib Require Fin.
From Backend Require NextChoice BufferedOrigin DirectManifest SelectCrossProtect LinkedRows.
From Backend Require PacketManifest PacketGuard PacketBridge LibraryPacket PacketReceipt.
From Backend Require Joint JointInvariant JointFamilies CallerCut LiveReturn LibraryOffer ImageExtended.
From Backend Require FastRoom.
From Backend Require JointSend LibraryTransmit LibraryCut LibraryReceipt SendCut.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require ColdCarry ColdRequest ChosenCall JointPolicy FixedPolicy.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Buffer.
Context {count : nat}.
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
Variable index : id.
Variable footprint0 : footprint.
Let A := files index.
Let w := active_world V index footprint0.
Let md := program A.
Let ge := env A.
Let table := SelectCrossEdge.table A.
Local Abbreviation runtime := (SelectCrossEdge.rt A).
Hypothesis Built : forall j, built (files j).
Hypothesis Linker : image_linked files locate units relocate.
Variable root : id.
Variable first : function_call.
Variable loader : option ColdRequest.snapshot.
Variable evidence : @SendCut.evidence count.
Variable Services : direct_services files locate V.
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable marks : id -> bool.
Hypothesis Gates : SendCut.named_with (loader:=loader) (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first.
Hypothesis ExitLaw : SendCut.ordinary_by raw V providers (FixedPolicy.effect loader extra L) evidence.
Hypothesis Report : JointFamilies.packet_return_with (extra:=extra) (loader:=loader) raw locate units relocate V providers root first (FixedPolicy.effect loader extra L).
Hypothesis Pop : JointFamilies.Pop (extra:=extra) raw V providers.
Local Abbreviation OutsideStep := (FixedPolicy.effect loader extra L).
Local Abbreviation allow_locals := true.
Context (os : list (list (list line))) (a : addresses runtime (output_lines os)) (c : function_call).
Hypothesis ChildRow : JointFamilies.PacketRow_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first index footprint0 c BufferedOrigin.ordinary.
Let B := File md (output_lines os) runtime a ge table.
Hypothesis Listing : A = B.
Local Abbreviation result := (ReturnCut.result_by (Gimso.ir_runs (FixedPolicy.effect loader extra L)) w ge).
Theorem segment (mode : routing a)
    s u pc f st locals label lead rest j cs m fuel pl rc d n sig args xs zs b obj addr :
  let tag : sigref := sig in
  let code := output_lines os in let base := call_machine c in let lo := layout_of md in
  let cut := cuts os md in let record := Lift.recorded (extra:=extra) w L (inv_by w md os a ge allow_locals mode) in
  let res := binding_of rc d in let call := mkCallSite label res n args rest j in
  let body := Call res (Global n) args :: rest in
  let initial := mkLConfig (mkLFrame f st locals None (Exec label (lead ++ body) j)) cs m fuel in
  let l := mkLConfig (mkLFrame f st locals None (Exec label body j)) cs m fuel in
  let lf := mkLFrame f st locals None (Exec label rest j) in let ws := Abi.fast_args args in
  let pop := import_pop args in let alloc := import_alloc args in
  let lines := SelectMixedCaller.invoke rc ws (SelectLibrarySpan.symbol_for n tag) in
  let resume := SelectCall.continuation false (pc + List.length (SelectMixedCaller.setup rc ws))%nat in
  let moves := release pop ++ rfast_result rc Registers (channels_of d) in let last := (resume + List.length moves)%nat in
  let R := fun lw cap => forall K ro, active_demands w md c initial u K ro -> home_lower w K m ro u lw cap in
  honest w runtime -> policy_of mode = policy_of (JointPolicy.mode (private:=extra) raw locate units relocate V providers index footprint0 BufferedOrigin.ordinary (FixedPolicy.policy (extra:=extra) loader raw locate units relocate V providers root first index footprint0 (JointFamilies.ptr arms) evidence) Linker (Services index)) ->
  unique_labels code = true -> NextChoice.check files provider locate relocate V index call sig = true ->
  NextChoice.loader files provider locate relocate V index call sig ->
  ExitHistory.trace w (LinkedIR.E_link_roots extra L) (call_memory c) m -> open_reached OutsideStep md ge c l -> stays_on mode lines ->
  SelectRouting.reaches mode c pc u -> inv_by w md os a ge allow_locals mode c initial pc u -> active_frame w md os a c s initial u ->
  fuel < 0 -> Fuse.prepared_insts lead = [] -> In (IFunc f) md -> SelectSuspended.call_suffix lf ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> depth rc mod 16 = 0 -> (local_objects f = [] -> locals = []) ->
  CallerCut.cut (extra:=extra) raw V providers index footprint0 BufferedOrigin.ordinary c l call xs ->
  LiveReturn.suspended (extra:=extra) raw V providers index footprint0 c l call xs ->
  home_of (lo_place lo f) rc d ->
  SelectMixed.mixed rc s u (view (lo_place lo f) st) R args xs zs ->
  (exists block, In block (fn_blocks f) /\ In (Call res (Global n) args) (b_insts block)) ->
  outside_name md n -> table n = Some b -> find_fn ge n = None -> external_target ge n = true -> is_free_name n = false ->
  fn_ret (callee b) = Abi.result_ret res -> Abi.call_symbol_signature res args = Some tag -> fast_object w n = None ->
  function_lower w n = Some obj -> generic_header w obj addr -> line_at a addr = None ->
  SelectLibrarySpan.capable tag res args = true ->
  SelectLibrarySpan.check_for os md n tag args rc d = true -> resume = (pc + List.length lines)%nat -> placed_at code pc lines ->
  (forall i, (pc < i < resume)%nat -> cut i = false) -> straight md os resume moves ->
  ordinary_cut os md last -> (forall m st, exists y, SelectDriver.site os md y (resume_at l call m st) last) ->
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut
    (rep os md (tracking OutsideStep md ge (fun _ => True) record)) c false initial pc u.
Proof.
  intros tag code base lo cut record res call body initial l lf ws pop alloc lines resume moves last R Honest Policy Unique
    Check Load Before Actual LocalCall
    Machine Inv State Neg Skip Member Suffix Plan Ctx Framed Depth Names CallCut Susp Home Mixed (block & Block & At) Outside Row Find
    Global Free Ret Sig Object Pin Header Entry Ok Span Len Here Inside Tail Cut Next.
  destruct (SelectLibrarySpan.checked _ _ _ _ _ _ _ Ok Span)
    as (dest & start & send & exit & adapter & srcs & -> & Result & Copies & Label & [Prefix Clear] & Send & [Transfer Quiet] & Bound & Return & Exit & End).
  pose proof Inv as [Ready External Origin _ _ Back _ _ Program _ Spare].
  destruct (SelectLibraryRun.packet _ _ _ _ _ _ _ _ _ _ Sig Ok Mixed) as (Fits & Count & Pack).
  assert (Cells : (List.length (SelectLibrary.buffer_args args) <= 32)%nat)
    by (unfold SelectLibrary.buffer_args; now rewrite length_map).
  destruct (SelectMixed.mixed_size _ _ _ _ _ _ _ _ Mixed) as [_ Width].
  destruct (mixed_depth args Count) as (Out & Alloc & Total). unfold promotion_depth in Total.
  fold pop alloc in Total,Out,Alloc. fold ws in Width.
  destruct (round16_bounds (8 + 8 * Zlength ws)) as [Fit Align].
  change (8 + 8 * Zlength ws <= alloc) in Fit. change (alloc mod 16 = 0) in Align.
  rewrite Zlength_correct,Width in Fit.
  assert (Room : import_room args = true) by (unfold import_room,stack_slack; apply Z.leb_le; fold pop alloc; lia).
  refine (LibraryTransmit.transmit_effect (extra:=extra) L OutsideStep w md os a ge c mode (ReturnCut.local_by (Gimso.ir_runs (FixedPolicy.effect loader extra L)) w ge) s u pc f st locals label lead rest j cs m fuel pl rc (General dest) n (SelectLibrarySpan.symbol_for n tag) args xs zs start
    LocalCall Honest Machine Inv State Neg Skip Member Suffix Plan Ctx Framed Depth Room Mixed Label Len Here Inside (proj1 Tail) _).
  intros ls entry K ro arrays links Route Reach Replay Address NZ Sep Frame Saved SP Base Range Aligned Map Bytes Locals Homes Active Packet Old New Slots Scan Lock Child Parents Linked Frames All.
  fold pop in SP. fold base in Range. fold l cut.
  destruct (chain_bounds _ _ _ _ _ _ Child) as (High & Limit & Thread).
  pose proof (limit_apart _ _ _ _ _ _ _ Ready (chain_nil md base base)) as Apart. fold base in Apart.
  assert (Low : 0 <= limit base - stack_slack).
  { destruct (ready_at _ _ _ Ready) as [[_ (spec & world & _ & _ & _ & Init & (_ & _ & _ & Low & _) & _)] _].
    unfold base. now rewrite Init. }
  assert (MapEntry : backed c entry) by (unfold backed; now rewrite Map).
  assert (Floor : limit base - stack_slack <= stack entry-24-alloc-32) by (unfold stack_slack; lia).
  set (p := SelectLibrarySpan.stem n tag).
  assert (At0 : label_pc (SelectCrossEdge.code A) (SelectLibrarySpan.symbol_for n tag) = Some start) by (rewrite Listing; exact Label).
  assert (Send0 : SelectLibrarySpan.send_pc (SelectCrossEdge.code A) n tag args start = Some send) by (rewrite Listing; exact Send).
  fold cut in Clear,Quiet. fold code in Send.
  set (rel := rep os md record).
  refine (track_by a mode ge (fun _ => True) record c _ l start entry result result (fun _ _ _ _ _ H => H) _ I Actual).
  rewrite (Clear start) by (split; [lia|apply Nat.lt_add_pos_r; apply Nat.lt_0_succ]).
  refine (PacketGuard.branch (E:=OutsideStep) (result:=result) w md a mode c ge lo l cut rel start ws alloc n (p ++ ".fail")%string tag
    (p ++ ".generic")%string send obj addr zs entry Honest Ready Pin Header Fits Send
    (history_at _ _ _ _ _ _ _ _ New) Thread Limit ltac:(fold base; lia) (SelectMixed.mixed_fit _ _ _ _ _ _ _ _ Mixed) Packet
    ltac:(change (stack entry + 8 + pop <= stack base); lia) Fit ltac:(change (pop + alloc + 24 <= stack_slack); unfold stack_slack; lia)
    ltac:(lia) ltac:(fold base; lia)
    ltac:(intros q Lq Hq; fold base in Hq; apply (SelectTrace.stack_word _ _ _ _ _ Ready MapEntry); fold base; lia) Prefix Clear _ _).
  { intros x Call Size Silent _ LX HX MX RangeX FloorX ResumeX. apply as_tree. rewrite Policy.
    refine (JointSend.getter_with (extra:=extra) raw units V providers locate relocate index footprint0 root first loader evidence Linker Services call sig start send Built Check At0 Send0
      c result cut rel B l x obj Listing Linker Outside (proj1 (initial_import _ _ _ Ready n Outside)) Pin Call Size Silent LX HX MX RangeX FloorX _).
    intros y Pair. specialize (ResumeX y Pair). apply as_tree in ResumeX. now rewrite Policy in ResumeX. }
  intros v Guard.
  set (at_call := (send + List.length (SelectThunkPacket.setup args))%nat).
  set (after := (send + List.length (SelectNamedSend.lines args))%nat) in *.
  assert (Index : after = S at_call) by (unfold after,at_call,SelectNamedSend.lines; rewrite length_app; cbn [List.length]; lia).
  refine (LibraryPacket.copies_to_call (E:=OutsideStep) (result:=result) w md a mode c ge lo l cut rel send entry alloc rc s u _ R _ xs zs n obj
      v Ready Pin _ Guard MapEntry ltac:(unfold stack_slack; lia) ltac:(lia)
      ltac:(fold base; lia) ltac:(fold base; lia) Pack Cells _ _ _).
  all: rewrite SelectLibraryRun.same_lines; fold after; try assumption.
    intros t child Stack Hist RSI LenArgs TLS Sent Page.
    pose proof Sent as (Mid & PC & Saves & MapMid & Same & BX & ThreadMid & _).
    assert (AlignedMid : stack child mod 16 = 8).
    { replace (stack child) with (stack entry - alloc - 32) by lia.
      rewrite Zminus_mod,(Zminus_mod (stack entry) alloc),Aligned,Align. reflexivity. }
    destruct (SelectLibraryFrame.protect w md os a ge c l call b pl rc s u ls K ro arrays entry child alloc (address_of a after)
      _ xs R (lc_frame initial) Program Ready Honest Reach Replay Frame Back Member Plan Ctx Framed NZ Saved Old Slots Child Parents
      Linked New Lock Frames All eq_refl Locals Homes Bytes Map ltac:(fold base; lia) AlignedMid Cells Sent eq_refl ltac:(intros J Live lw cap Root; now apply Root) Active)
      as (Heap & Head & Chain & Away & Valid & OriginRow & Enter & thread & Reg).
    set (k := address_of a after).
    set (inner := SelectImport.invoke b xs m t k).
    set (F := import_context md c l call b k child links K ro arrays).
    set (D := snapshot md (waiting_calls l call) links c inner (registered_frame w) (reserved child) K).
    assert (Lim : limit t = limit base).
    { pose proof Enter as (_ & _ & _ & _ & Lim & _). change (limit child = limit base) in Lim.
      rewrite <- Lim. unfold limit. rewrite TLS,ThreadMid. apply read_at_agree. intros i I. change (0 <= i < 8) in I.
      symmetry. unfold child,push_address. rewrite wrap_small by (pose proof (get_reg_range S64 RSP t); fold (stack t) in *; lia).
      apply write_bytes_outside. cbn. fold base. lia. }
    assert (Ask : SelectLibrary.generic_ask w md a table c call b xs m at_call t F thread D).
    { unfold SelectLibrary.generic_ask. cbn zeta. rewrite <- Index.
      split; [exact Row|]. split; [exact Object|]. split; [exists f,block; auto|]. rewrite RSI.
      split; [exact Pin|]. split; [exact Hist|]. destruct (proj2 Header t m Hist) as (_ & _ & Access & Word).
      split; [exact Access|]. split.
      { unfold SelectLibrary.target. rewrite RSI. change (line_at a (word_at t (obj+8)) = None). now rewrite Word. }
      split; [exact (proj1 (placed_cons _ _ _ _ (proj2 (placed_split _ _ _ _ Transfer))))|].
      split; [exact (proj1 (placed_cons _ _ _ _ (proj1 Return)))|]. split.
      { change (limit t <= stack child - 24 + promotion_depth args). unfold promotion_depth. fold pop alloc. lia. }
      exact (conj eq_refl (conj Bound (conj Valid (conj OriginRow (conj Enter Reg))))). }
    pose proof (SelectLibraryRun.same_lines args) as SameSetup.
    unfold SelectNamedSend.lines in SameSetup. apply app_inv_tail in SameSetup.
    rewrite SameSetup. apply as_tree. rewrite Policy.
    assert (Chosen : ChosenCall.sent extra (FixedPolicy.keep loader) raw V providers index BufferedOrigin.ordinary c call xs (lc_mem l)).
    { intro Keep. exists l. split.
      - apply ColdCarry.ordinary. unfold FixedPolicy.effect in Actual. now rewrite Keep in Actual.
      - exact (conj (or_introl (conj eq_refl (conj eq_refl (conj Find (conj Global Free))))) (conj (proj1 (proj2 (proj2 CallCut))) eq_refl)). }
    refine (JointSend.handoff_with (extra:=extra) raw units V providers locate relocate index footprint0 root first loader evidence Linker Services call sig start send Built Check Load At0 Send0
      c result cut rel library provide marks Gates ChildRow ExitLaw Report Pop B l t b xs F thread D Listing Honest Ready CallCut Chosen Ask
      ltac:(change (S at_call < List.length code)%nat; now rewrite <- Index) Page ltac:(fold base; lia) ltac:(fold base; lia) _).
    intros provider_id v' o m' _ Delivery Receipt _.
    destruct (LiveReturn.resume (extra:=extra) raw V providers index footprint0 c l call xs o m' Susp (conj (conj (FixedPolicy.erase loader extra L _ _ _ _ _ _ (proj1 (proj1 Receipt))) (proj2 (proj1 Receipt))) (proj2 Receipt))) as [Shift Scope].
    destruct Receipt as (Accepted & Paid & _).
    pose proof (ExitHistory.returned w (LinkedIR.E_link_roots extra L) _ _ _ _ _ _ _ Before (conj (FixedPolicy.erase loader extra L _ _ _ _ _ _ (proj1 Accepted)) (proj2 Accepted)) Paid) as After.
    assert (Prior : SelectLibraryLocals.scoped cs m m').
    { intros r z (idx & fr & pd & x & size & Hit & InRow & Read). apply Scope.
      exists (S idx),fr,pd,x,size. auto. }
    assert (Pending : local_objects f <> [] -> SelectLocalPrefix.declarations rest <> [] -> forall low z,
      fst (local_space w) <= low -> SelectLocalSpace.room (low,snd (local_space w)) m z ->
      SelectLocalSpace.room (low,snd (local_space w)) m' z).
    { intros Has _. destruct Gates as (_ & _ & _ & _ & Laws & _).
      apply (FastRoom.pending c w _ _ Paid); [apply (proj1 (Laws index))|apply (proj2 (Laws index))]; exists f; auto. }
    cbn [B SelectCrossEdge.addr call site_args] in Delivery. fold at_call in Delivery. rewrite <- Index in Delivery.
    destruct Delivery as (fr & budget & ir & K' & ro' & arrays' & _ & _ & _ & _ & _ & _ & _ & _ & _ &
      (_ & _ & BP & Regs & Top) & Parents' & Buffer & NewHeap & Lock' & Back' & Limit' & Slots' & Held).
    destruct (Buffer res Ret) as [ClearBit Payload].
    exists l. split; [apply rt_refl|]. refine (eq_ind _ (fun policy => SelectRun.tree a OutsideStep policy FileCall.owned result ge lo c cut rel (cut (S at_call)) l (S at_call) v') _ _ Policy). apply as_tree. cbn [call site_args]. fold at_call. rewrite <- Index.
    assert (Kind : fn_ret (call_function inner) = result_type rc dest).
    { change (fn_ret (callee b) = result_type rc dest). rewrite Ret. unfold res. destruct dest as [[x|]|x]; reflexivity. }
    assert (RBX : get_reg S64 RBX v' = tls base) by (exact (eq_trans (Regs HRbx ltac:(simpl; auto)) BX)).
    refine (SelectLibrarySpan.receive (OutsideStep:=OutsideStep) (result:=result) (rebind w D) md os a mode c ge rel l after v' exit p rc dest adapter srcs
      inner K' m' ro' o k Result Copies Unique Exit Return (initial_cc _ _ _ Ready) Back' RBX ThreadMid Kind
      (SelectCall.clear_bit _ ClearBit) (SelectLibrarySpan.compiled_reply Payload) _).
    intros y BY MY BPY RegY Words Root.
    assert (Control : frame_ready l) by (split; [reflexivity|]; split; [exact Names|]; split; [exact Neg|intros; discriminate]).
    assert (Site : external_site ge (config_of lo l) call) by (split; [reflexivity|]; split; [reflexivity|]; split; [exact Find|now split]).
    destruct (LibraryReceipt.restore_scoped (allow_locals:=true) (result:=result) w md os a ge c l call b xs o m' t entry s u pl rc ls K ro arrays (General dest) k resume
      v' y (reserved child) K' ro' arrays' Program Ready Reach Replay Control Locals
      Prior (fun _ => Scope) Pending
      Site (SelectMixed.mixed_values _ _ _ _ _ _ _ _ _ Mixed)
      Accepted Plan Ctx Framed NZ Home eq_refl Frame Back Saved (eq_trans SP Base) ltac:(change (0 <= pop <= stack_slack - 16); unfold stack_slack; lia)
      Saves ThreadMid Head Chain Frames Heap (linked_origins _ _ Honest) Away Valid BY MY (eq_trans BPY BP)
      ltac:(intros r In; rewrite RegY; [now apply Regs|destruct r; simpl in In |- *; intuition discriminate]) Top Parents' Words Root
      NewHeap Lock' Back' Limit' Slots' Held (fun _ => Shift) _ After) as [SavedWords Done].
    refine (LibraryCut.leave_effect (extra:=extra) L OutsideStep w md os a ge c mode s rc (General dest) pop resume l call exit y initial pc u Inv Spare Tail Cut Next End _).
      eapply conclude; [exact (return_to_caller a c ge lo l exit resume entry y ltac:(lia) ltac:(fold base; lia) SavedWords Address)|].
      intros dst last' z (-> & -> & ->). split; [reflexivity|]. split; [reflexivity|exact Done].
Qed.
End Buffer.
End PrivateRoots.
