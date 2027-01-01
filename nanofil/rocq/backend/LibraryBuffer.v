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
From Backend Require ReturnCut Lift ExitHistory LibraryReceipt LibraryMixed LibraryTransmit LibraryCut LibraryPacket SelectLibraryRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Buffer.
Variable L : LinkedIR.links.
Variable OutsideStep leaf : OpenIR.effect.
Hypothesis LinkReply : LibraryMixed.bridge (extra:=extra) L leaf OutsideStep.
Local Abbreviation allow_locals := true.
Context (w : world) (md : Syntax.module) (os : list (list (list line))) {rt : linkage}
    (a : addresses rt (output_lines os)) (ge : genv) (table : imports) (c : function_call).
Local Abbreviation result := (ReturnCut.result_by (Gimso.ir_runs OutsideStep) w ge).
Theorem library_effect (mode : routing a)
    s u pc f st locals label lead rest j cs m fuel pl rc d n sig args xs zs b obj addr :
  let tag := SigNumber sig in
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
  honest w rt -> SelectLibrary.library_imports w md a ge table leaf c -> unique_labels code = true ->
  L ge n = None -> ExitHistory.trace w (LinkedIR.E_link_roots extra L) (call_memory c) m -> open_reached OutsideStep md ge c l ->
  stays_on mode lines -> stays_on mode (SelectOutsideForm.setup n sig args) ->
  (forall v, word_at v (effective_address (mkAddress RSI 8) v) = addr -> stays mode generic_line v) ->
  reaches mode c pc u -> inv_by w md os a ge allow_locals mode c initial pc u -> active_frame w md os a c s initial u ->
  fuel < 0 -> Fuse.prepared_insts lead = [] -> In (IFunc f) md -> SelectSuspended.call_suffix lf ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> depth rc mod 16 = 0 -> (local_objects f = [] -> locals = []) ->
  LibraryReceipt.rows (extra:=extra) allow_locals md ge l call xs -> home_of (lo_place lo f) rc d ->
  SelectMixed.mixed rc s u (view (lo_place lo f) st) R args xs zs ->
  (exists block, In block (fn_blocks f) /\ In (Call res (Global n) args) (b_insts block)) ->
  table n = Some b -> outside_name md n -> find_fn ge n = None -> external_target ge n = true -> is_free_name n = false ->
  fn_ret (callee b) = Abi.result_ret res -> Abi.call_symbol_signature res args = Some tag -> fast_object w n = None ->
  function_lower w n = Some obj -> generic_header w obj addr -> entry_for a addr (symbol_name b) ->
  label_pc code (getter_symbol (name_text n)) = None -> SelectLibrarySpan.capable tag res args = true ->
  SelectLibrarySpan.check_for os md n tag args rc d = true -> resume = (pc + List.length lines)%nat -> placed_at code pc lines ->
  (forall i, (pc < i < resume)%nat -> cut i = false) -> straight md os resume moves ->
  ordinary_cut os md last -> (forall m st, exists y, SelectDriver.site os md y (resume_at l call m st) last) ->
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut
    (rep os md (tracking OutsideStep md ge (fun _ => True) record)) c false initial pc u.
Proof.
  intros tag code base lo cut record res call body initial l lf ws pop alloc lines resume moves last R Honest Library Unique
    Miss Before Actual LocalCall LocalSetup LocalGeneric
    Machine Inv State Neg Skip Member Suffix Plan Ctx Framed Depth Names Effects Home Mixed (block & Block & At) Row Outside Find
    Global Free Ret Sig Object Pin Header Entry Getter Ok Span Len Here Inside Tail Cut Next.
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
  refine (LibraryTransmit.transmit_effect (extra:=extra) L OutsideStep w md os a ge c mode (ReturnCut.local_by (Gimso.ir_runs OutsideStep) w ge) s u pc f st locals label lead rest j cs m fuel pl rc (General dest) n (SelectLibrarySpan.symbol_for n tag) args xs zs start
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
  pose proof (SelectLibraryMachine.branch (result:=result) w md a c ge lo l start ws alloc n (p ++ ".fail")%string tag
    (p ++ ".generic")%string send obj addr zs entry Honest Ready (proj1 (initial_import _ _ _ Ready n Outside)) Pin Getter Header
    (conj Fits Send) (history_at _ _ _ _ _ _ _ _ New) Thread Limit ltac:(fold base; lia) (SelectMixed.mixed_fit _ _ _ _ _ _ _ _ Mixed) Packet
    ltac:(change (stack entry + 8 + pop <= stack base); lia) Fit ltac:(change (pop + alloc + 24 <= stack_slack); unfold stack_slack; lia)
    ltac:(lia) ltac:(fold base; lia) ltac:(rewrite Zminus_mod,(Zminus_mod (stack entry) 24),Aligned,Align; reflexivity)
    ltac:(intros q A B; fold base in B; apply (SelectTrace.stack_word _ _ _ _ _ Ready MapEntry); fold base; lia)) as Branch.
  fold cut in Clear,Quiet. fold code in Send.
  set (rel := rep os md record).
  refine (track_by a mode ge (fun _ => True) record c _ l start entry result result (fun _ _ _ _ _ H => H) _ I Actual).
  rewrite (Clear start) by (split; [lia|apply Nat.lt_add_pos_r; apply Nat.lt_0_succ]).
  refine (placed_local (OutsideStep:=OutsideStep) mode c ge lo cut rel _ _ l _ _ start l entry
    _ (rt_refl _ _ _) Prefix eq_refl ltac:(intros; apply Clear; lia) Branch).
  2: { intros line InLine. apply LocalSetup. apply in_or_app. now left. }
  intros dst next v i _ (-> & -> & Guard) To.
  change (SelectLibrarySpan.send_pc code n tag args start = Some i) in To.
  rewrite Send in To. injection To as <-.
  set (at_call := (send + List.length (SelectThunkPacket.setup args))%nat).
  set (after := (send + List.length (SelectNamedSend.lines args))%nat) in *.
  assert (Index : after = S at_call) by (unfold after,at_call,SelectNamedSend.lines; rewrite length_app; cbn [List.length]; lia).
  refine (LibraryPacket.send (E:=OutsideStep) (result:=result) w md a mode c ge lo l cut rel send entry alloc rc s u _ R _ xs zs n obj addr
      (symbol_name b) v Honest Ready Pin Header Entry _ Guard MapEntry ltac:(unfold stack_slack; lia) ltac:(lia)
      ltac:(fold base; lia) ltac:(fold base; lia) Pack Cells _ _ LocalGeneric _).
  all: rewrite SelectLibraryRun.same_lines; fold after; try assumption.
    intros t child Stack Hist RSI LenArgs TLS Sent.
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
    assert (RBX : get_reg S64 RBX v' = tls base) by (exact (eq_trans (Regs HRbx ltac:(simpl; auto)) BX)).
    refine (SelectLibrarySpan.receive (OutsideStep:=OutsideStep) (result:=result) (rebind w D) md os a mode c ge rel l after v' exit p rc dest adapter srcs
      inner K' m' ro' o k Result Copies Unique Exit Return (initial_cc _ _ _ Ready) Back' RBX ThreadMid Kind ClearBit Payload _).
    intros y BY MY BPY RegY Words Root.
    assert (Control : frame_ready l) by (split; [reflexivity|]; split; [exact Names|]; split; [exact Neg|intros; discriminate]).
    assert (Site : external_site ge (config_of lo l) call) by (split; [reflexivity|]; split; [reflexivity|]; split; [exact Find|now split]).
    destruct (LibraryMixed.through (extra:=extra) w L ge call xs _ m o m' Miss Before (LibraryMixed.forget L leaf OutsideStep LinkReply _ _ _ _ _ _ (proj1 Safe))) as (_ & _ & After & _).
    pose proof (LibraryMixed.accept L leaf OutsideStep LinkReply ge call xs m o _ Miss Safe) as Accepted.
    destruct (LibraryReceipt.resume_delivery (extra:=extra) (allow_locals:=allow_locals) (result:=result) w md os a ge c l call b xs o m' t entry s u pl rc ls K ro arrays (General dest) k resume
      v' y (reserved child) K' ro' arrays' Program Ready Reach Replay Control Locals
      Effects (LibraryMixed.forget L leaf OutsideStep LinkReply _ _ _ _ _ _ (proj1 Safe))
      Site (SelectMixed.mixed_values _ _ _ _ _ _ _ _ _ Mixed)
      Accepted Plan Ctx Framed NZ Home eq_refl Frame Back Saved (eq_trans SP Base) ltac:(change (0 <= pop <= stack_slack - 16); unfold stack_slack; lia)
      Saves ThreadMid Head Chain Frames Heap (linked_origins _ _ Honest) Away Valid BY MY (eq_trans BPY BP)
      ltac:(intros r In; rewrite RegY; [now apply Regs|destruct r; simpl in In |- *; intuition discriminate]) Top Parents' Words Root
      NewHeap Lock' Back' Limit' Slots' Held Reserve _ After) as [SavedWords Done].
    refine (LibraryCut.leave_effect (extra:=extra) L OutsideStep w md os a ge c mode s rc (General dest) pop resume l call exit y initial pc u Inv Spare Tail Cut Next End _).
      eapply conclude; [exact (return_to_caller a c ge lo l exit resume entry y ltac:(lia) ltac:(fold base; lia) SavedWords Address)|].
      intros dst last' z (-> & -> & ->). split; [reflexivity|]. split; [reflexivity|exact Done].
Qed.
End Buffer.
Definition library_segment L w md os {rt} (a : addresses rt (output_lines os)) :=
  library_effect L _ _ (LibraryMixed.ordinary (extra:=extra) L) w md os a.
End PrivateRoots.
