(** A generic library call copies its arguments and result through the
    thread buffer. We follow the [[thunk]] in the caller's file and
    record the helper's effect before the caller resumes. *)
From Stdlib Require Import List String Bool ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance ExternalMachine.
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
From Backend Require ReturnCut SelectLibraryRun RootLibraryTransmit RootLibraryPrefix RootLibraryFrame RootLibraryPacket
  RootKind RootSaved RootCarry RootDelivery RootThunkReturn RootPosition ProviderRoot PacketRoot RootScan
  BufferedOrigin ImageOrigin RootSegment PacketTransfer SelectProjection History SelectBank.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Section Buffer.
Variable L : LinkedIR.links.
Local Abbreviation OutsideStep := (LinkedIR.E_link L).
Context (w : world) (md : Syntax.module) (os : list (list (list line))) {rt : linkage}
    (a : addresses rt (output_lines os)) (ge : genv) (table : imports) (c : function_call).

(** The public call determines which bytes a library can borrow.
    For an ordinary entry without a buffer, this is exactly the
    contract used by the fixed caller in [LibraryBuffer.library_segment]. *)
Definition answers := forall site b xs m p t F thread D,
  BufferedOrigin.generic_ask w md a table c BufferedOrigin.ordinary site b xs m p t F thread D ->
  SelectLibrary.library_answer w a ge E_safe site b xs m p t F D.

Lemma fixed : BufferedOrigin.buffered c = false ->
  (answers <-> SelectLibrary.library_imports w md a ge table E_safe c).
Proof.
  intro Fixed. unfold answers,SelectLibrary.library_imports.
  split; intros Law site b xs m p t F thread D Ask; apply (Law site b xs m p t F thread D);
    now apply (BufferedOrigin.generic_ask_fixed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fixed).
Qed.

Context (root : function_call) (test : PacketRoot.adapter c = true).
Local Abbreviation result := (ReturnCut.result (extra:=nil) L w ge).

(** The private caller pushes the return address. The public adapter
    owns the packet and the IR history. We join them at the call,
    then carry the library's result back to the next caller cut. *)
Theorem library_segment (mode : routing a)
    s u pc f st locals label rest j cs m fuel pl rc d n sig args xs zs b obj addr :
  let tag := SigNumber sig in
  let code := output_lines os in let base := call_machine c in let lo := layout_of md in
  let cut := cuts os md in
  let res := binding_of rc d in let call := mkCallSite label res n args rest j in
  let body := Call res (Global n) args :: rest in
  let initial := mkLConfig (mkLFrame f st locals None (Exec label body j)) cs m fuel in
  let l := mkLConfig (mkLFrame f st locals None (Exec label body j)) cs m fuel in
  let lf := mkLFrame f st locals None (Exec label rest j) in let ws := Abi.fast_args args in
  let pop := import_pop args in let alloc := import_alloc args in
  let lines := SelectMixedCaller.invoke rc ws (SelectLibrarySpan.symbol_for n tag) in
  let resume := SelectCall.continuation false (pc + List.length (SelectMixedCaller.setup rc ws))%nat in
  let moves := release pop ++ rfast_result rc Registers (channels_of d) in let last := (resume + List.length moves)%nat in
  let R := fun lw cap => forall K ro, active_demands w md c initial u K ro -> home_lower w K m ro u lw cap in
  honest w rt -> answers -> unique_labels code = true ->
  L ge n = None ->
  stays_on mode lines -> stays_on mode (SelectOutsideForm.setup n sig args) ->
  (forall v, word_at v (effective_address (mkAddress RSI 8) v) = addr -> stays mode generic_line v) ->
  RootDelivery.indexed w md os a ge root OutsideStep mode c initial pc u -> active_frame w md os a root s initial u ->
  fuel < 0 -> In (IFunc f) md -> SelectSuspended.call_suffix lf ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> depth rc mod 16 = 0 -> (local_objects f = [] -> locals = []) ->
  local_objects f = [] -> home_of (lo_place lo f) rc d ->
  SelectMixed.mixed rc s u (view (lo_place lo f) st) R args xs zs ->
  (exists block, In block (fn_blocks f) /\ In (Call res (Global n) args) (b_insts block)) ->
  table n = Some b -> outside_name md n -> find_fn ge n = None -> external_target ge n = true -> is_free_name n = false ->
  fn_ret (callee b) = Abi.result_ret res -> Abi.call_symbol_signature res args = Some tag -> fast_object w n = None ->
  function_lower w n = Some obj -> generic_header w obj addr -> entry_for a addr (symbol_name b) ->
  label_pc code (getter_symbol (name_text n)) = None -> SelectLibrarySpan.capable tag res args = true ->
  SelectLibrarySpan.check_for os md n tag args rc d = true -> resume = (pc + List.length lines)%nat -> placed_at code pc lines ->
  (forall i, (pc < i < resume)%nat -> cut i = false) -> straight md os resume moves ->
  ordinary_cut os md last -> (forall m st, exists y, SelectDriver.site os md y (resume_at l call m st) last) ->
  RootDelivery.calls OutsideStep w md os a mode ge c result (RootKind.Adapter root test) false initial pc u.
Proof.
  intros tag code base lo cut res call body initial l lf ws pop alloc lines resume moves last R Honest Library Unique
    Miss LocalCall LocalSetup LocalGeneric
    Inv State Neg Member Suffix Plan Ctx Framed Depth Names Empty Home Mixed (block & Block & At) Row Outside Find
    Global Free Ret Sig Object Pin Header Entry Getter Ok Span Len Here Inside Tail Cut Next.
  destruct (SelectLibrarySpan.checked _ _ _ _ _ _ _ Ok Span)
    as (dest & start & send & exit & adapter & srcs & -> & Result & Copies & Label & [Prefix Clear] & Send & [Transfer Quiet] & Bound & Return & Exit & End).
  pose proof (proj1 Inv) as [Facts _ _ Program _ _ Back Anchor _ _ _ _ Bank].
  pose proof (RootCarry.setup _ _ _ _ _ _ test _ Facts Anchor) as Ready.
  pose proof (RootSaved.ready _ _ _ _ Ready) as G.
  destruct (RootCarry.lookup _ _ _ _ _ _ test _ Anchor) as (apc & PC0 & Found).
  assert (Lookup : line_at a (caller_pc (call_machine root)) = Some apc) by now rewrite PC0.
  unfold RootKind.anchor in Anchor. rewrite test in Anchor.
  destruct Anchor as (p0 & i0 & pc0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Survive & _).
  unfold ImageOrigin.backed,ImageOrigin.lent in Back. rewrite test in Back. change (PacketRoot.backed c u) in Back.
  pose proof (RootSaved.root _ _ _ _ Ready) as Pair. pose proof (ProviderRoot.below _ _ Pair) as Less.
  destruct Pair as (_ & (_ & _ & _ & _ & T0 & L0 & _) & _). fold base in Less,T0,L0.
  destruct (RootSaved.limits _ _ _ _ Ready) as (Low & Apart & _). fold base in Low,Apart.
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
  refine (RootLibraryTransmit.transmit_segment_by L w md os a ge c root test mode (ReturnCut.local L w ge) s u pc f st locals label rest j cs m fuel pl rc (General dest) n (SelectLibrarySpan.symbol_for n tag) args xs zs start
    LocalCall Honest Inv State Neg Member Suffix Plan Ctx Framed Depth Room Mixed Label Len Here Inside (proj1 Tail) _).
  intros ls entry K ro arrays links Reach Replay Address NZ Sep Frame Saved SP Base Range Aligned Map Bytes Active Packet Old New Slots Scan Lock Child Parents Linked Frames All.
  fold pop in SP.  fold l cut.
  destruct (chain_bounds _ _ _ _ _ _ Child) as (High & Limit & Thread).
  assert (MapEntry : PacketRoot.backed c entry) by (unfold PacketRoot.backed; now rewrite Map).
  assert (Floor : limit base - stack_slack <= stack entry-24-alloc-32) by (unfold stack_slack; lia).
  set (p := SelectLibrarySpan.stem n tag).
  pose proof (RootLibraryPrefix.branch c (result:=result) w md a root ge lo l start ws alloc n (p ++ ".fail")%string tag
    (p ++ ".generic")%string send obj addr zs entry Honest Ready (proj1 (PacketRoot.Generic.initial_import _ _ _ G n Outside)) Pin Getter Header
    (conj Fits Send) (history_at _ _ _ _ _ _ _ _ New) Thread Limit ltac:(fold base; lia) (SelectMixed.mixed_fit _ _ _ _ _ _ _ _ Mixed) Packet
    ltac:(change (stack entry + 8 + pop <= stack (call_machine root)); lia) Fit ltac:(change (pop + alloc + 24 <= stack_slack); unfold stack_slack; lia)
    ltac:(lia) ltac:(fold base; lia) ltac:(rewrite Zminus_mod,(Zminus_mod (stack entry) 24),Aligned,Align; reflexivity)
    ltac:(intros q A B; fold base in B; apply (RootScan.stack_word _ _ _ _ _ G MapEntry); fold base; lia)) as Branch.
  fold cut in Clear,Quiet. fold code in Send.
  set (rel := RootPosition.body OutsideStep w md os a ge c test false (RootKind.support w md os a mode) []).
  rewrite (Clear start) by (split; [lia|apply Nat.lt_add_pos_r; apply Nat.lt_0_succ]).
  refine (RootSegment.placed_local (OutsideStep:=OutsideStep) mode c ge lo cut rel _ _ l _ _ start l entry
    _ (rt_refl _ _ _) Prefix eq_refl ltac:(intros; apply Clear; lia) (RootSegment.adapter_fragment (ReturnCut.local L w ge) c root a ge lo _ _ _ _ _ apc (RootSaved.root _ _ _ _ Ready) Lookup Branch)).
  2: { intros line InLine. apply LocalSetup. apply in_or_app. now left. }
  intros dst next v i _ (-> & -> & Guard) To.
  change (SelectLibrarySpan.send_pc code n tag args start = Some i) in To.
  rewrite Send in To. injection To as <-.
  set (at_call := (send + List.length (SelectThunkPacket.setup args))%nat).
  set (after := (send + List.length (SelectNamedSend.lines args))%nat) in *.
  assert (Index : after = S at_call) by (unfold after,at_call,SelectNamedSend.lines; rewrite length_app; cbn [List.length]; lia).
  refine (RootLibraryPacket.send (E:=OutsideStep) (result:=result) w md a mode root ge lo l cut rel c apc (ReturnCut.local L w ge) Lookup send entry alloc rc s u _ R _ xs zs n obj addr
      (symbol_name b) v Honest Ready Pin Header Entry _ Guard MapEntry ltac:(unfold stack_slack; lia) ltac:(lia)
      ltac:(fold base; lia) ltac:(fold base; lia) Pack Cells _ _ LocalGeneric _).
  all: rewrite SelectLibraryRun.same_lines; fold after; try assumption.
    intros t child Stack Hist RSI LenArgs TLS Sent.
    pose proof Sent as (Mid & PC & Saves & MapMid & Same & BX & ThreadMid & _).
    assert (AlignedMid : stack child mod 16 = 8).
    { replace (stack child) with (stack entry - alloc - 32) by lia.
      rewrite Zminus_mod,(Zminus_mod (stack entry) alloc),Aligned,Align. reflexivity. }
    assert (NoLoc : Forall (fun p => local_objects (lf_fn (fst p)) = [] /\ lf_locals (fst p) = []) (waiting_calls l call)).
    { constructor; [split; [exact Empty|exact (Names Empty)]|exact (proj1 Bank)]. }
    destruct (RootLibraryFrame.protect w md os a ge c root l call b pl rc s u ls K ro arrays entry child alloc (address_of a after)
      _ xs R (lc_frame initial) Program Ready Survive Honest Reach Replay Frame MapEntry Member Plan Ctx Framed NZ Saved Old Scan Child Parents
      Linked New Lock All NoLoc Bytes Map ltac:(fold base; lia) AlignedMid Cells Sent eq_refl ltac:(intros J Live lw cap Root; now apply Root) Active)
      as (Heap & Head & Chain & Away & ChildLinks & Valid & OriginRow & Enter & thread & Reg).
    set (k := address_of a after).
    set (inner := SelectImport.invoke b xs m t k).
    set (F := SelectContext.Context base (BufferedOrigin.lent c) k links (SelectProjection.local_projection md (waiting_calls l call) links m base child) K ro arrays (args_of (callee b))).
    set (D := snapshot md (waiting_calls l call) links c inner (registered_frame w) (reserved child) K).
    assert (Lim : limit t = limit base).
    { pose proof Enter as (_ & _ & _ & _ & Lim & _). change (limit child = limit base) in Lim.
      rewrite <- Lim. unfold limit. rewrite TLS,ThreadMid. apply read_at_agree. intros i I. change (0 <= i < 8) in I.
      symmetry. unfold child,push_address. rewrite wrap_small by (pose proof (get_reg_range S64 RSP t); fold (stack t) in *; lia).
      apply write_bytes_outside. cbn. fold base. lia. }
    assert (Ask : BufferedOrigin.generic_ask w md a table c BufferedOrigin.ordinary call b xs m at_call t F thread D).
    { unfold BufferedOrigin.generic_ask. cbn zeta. rewrite <- Index.
      split; [exact Row|]. split; [exact Object|]. split; [exists f,block; auto|]. rewrite RSI.
      split; [exact Pin|]. split; [exact Hist|]. destruct (proj2 Header t m Hist) as (_ & _ & Access & Word).
      split; [exact Access|]. split.
      { unfold SelectLibrary.target. rewrite RSI. change (line_at a (word_at t (obj+8)) = None). rewrite Word. exact (proj1 Entry). }
      split; [exact (proj1 (placed_cons _ _ _ _ (proj2 (placed_split _ _ _ _ Transfer))))|].
      split; [exact (proj1 (placed_cons _ _ _ _ (proj1 Return)))|]. split.
      { change (limit t <= stack child - 24 + promotion_depth args). unfold promotion_depth. fold pop alloc. lia. }
      exact (conj eq_refl (conj Bound (conj Valid (conj OriginRow (conj Enter Reg))))). }
    specialize (Library _ _ _ _ _ _ _ _ _ Ask). unfold SelectLibrary.library_answer in Library. cbn zeta in Library.
    rewrite <- Index in Library. destruct (call_helper rt (symbol_name b) t) as [v'|]; [|exact Library].
    destruct Library as (o & m' & (K' & ro' & arrays' & _ & (_ & _ & BP & Regs & Top) & Parents' & ClearBit & Payload &
      NewHeap & Lock' & Back' & Limit' & Slots' & Held & Reserve) & Safe).
    assert (Kind : fn_ret (call_function inner) = result_type rc dest).
    { change (fn_ret (callee b) = result_type rc dest). rewrite Ret. unfold res. destruct dest as [[x|]|x]; reflexivity. }
    rewrite T0 in BX,ThreadMid.
    assert (Mapped : PacketRoot.backed c v').
    { intros x X. apply Back'. unfold F,SelectContext.loan,BufferedOrigin.lent,BufferedOrigin.buffered. rewrite test. now apply (proj1 (PacketTransfer.physical_loan _ _ test)). }
    assert (RBX : get_reg S64 RBX v' = tls base) by (exact (eq_trans (Regs HRbx ltac:(simpl; auto)) BX)).
    refine (RootThunkReturn.receive (OutsideStep:=OutsideStep) (result:=result) (rebind w D) md os a mode root ge rel l after v' exit p rc dest adapter srcs
      inner K' m' ro' o k c apc w (ReturnCut.local L w ge) Ready Lookup Result Copies Unique Exit Return Mapped RBX ThreadMid Kind ClearBit Payload _).
    intros y BY MY BPY RegY Words Root.
    assert (Control : frame_ready l) by (split; [reflexivity|]; split; [exact Names|]; split; [exact Neg|intros; discriminate]).
    assert (Site : external_site ge (config_of lo l) call) by (split; [reflexivity|]; split; [reflexivity|]; split; [exact Find|now split]).
    assert (Accepted : LinkedIR.accepted OutsideStep ge call xs m o m') by (split; [exists O;exact (conj Miss (proj1 Safe))|exact (proj2 Safe)]).
    assert (Paid : History.paid w m m').
    { split; [exact (proj2 (LinkedIR.library_rows _ _ _ _ _ _ (proj1 Safe)))|].
      intros origin ls0 _ Spare High0 Stable lo0 n0 Start N Room0.
      exact (SelectBank.library_reserved _ _ _ _ _ _ _ _ _ _ (proj1 Safe) (Z.le_trans _ _ _ High0 Start) (Spare High0 Stable lo0 n0 Start N Room0)). }
    destruct (RootThunkReturn.restore_delivery (OutsideStep:=OutsideStep) (result:=result) w md os a ge c root l call b xs o m' t entry s u pl rc ls K ro arrays dest k resume
      v' y (reserved child) K' ro' arrays' Program Ready ChildLinks Reach Replay Control Bank Empty
      Site (SelectMixed.mixed_values _ _ _ _ _ _ _ _ _ Mixed)
      Accepted Plan Ctx Framed NZ Home eq_refl Frame Back Saved (eq_trans SP Base) ltac:(change (0 <= pop <= stack_slack - 16); unfold stack_slack; lia)
      Saves ThreadMid Head Chain Frames Heap (linked_origins _ _ Honest) Away Valid BY MY (eq_trans BPY BP)
      ltac:(intros r In; rewrite RegY; [now apply Regs|destruct r; simpl in In |- *; intuition discriminate]) Top Parents' Words Root
      NewHeap Lock' Mapped Limit' Slots' Held Paid) as [SavedWords Done].
    refine (RootThunkReturn.leave (E:=OutsideStep) (ReturnCut.local L w ge) w md os a ge c root mode s rc dest pop resume l call exit y pc u _ entry child test Inv Paid _ Tail Cut Next End ltac:(lia) ltac:(lia) Address (conj SavedWords Done)).
    intros x X. unfold RootSaved.window in X. fold base in X. rewrite Same; [apply Bytes;lia| |lia].
    unfold cc. rewrite T0. intro Hit. apply (proj2 (proj2 (PacketRoot.Generic.initial_cc _ _ _ G) x Hit)). fold base. lia.
Qed. End Buffer.
