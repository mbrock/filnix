(** A generic library call copies its arguments and result through the
    thread buffer. We follow the [[thunk]] in the caller's file and
    record the helper's effect before the caller resumes. *)
From Backend Require BufferedPacketFrame BufferedBase BufferedFrame BufferedScan FixedSender
  BufferedOrigin BufferedInvoke BufferedReceipt BufferedGuard BufferedLibraryPacket BufferedThunkReturn
  BufferedLibraryTransmit SelectSuspended SelectMixed SelectMixedCaller SelectNamedSend
  SelectThunkPacket SelectLibrary SelectLibrarySpan SelectContext SelectFramed SelectLibraryLocals
  SelectLibraryRun PacketRoot SelectProjection History PacketVisit BufferEntry SelectLocalPrefix
  SelectLocalSpace SelectLocalState.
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
From Backend Require Import SelectRouting SelectTrack.
From Backend Require Import SelectContext SelectFramedSafety SelectStubPrefix.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Buffer.
Variable OutsideStep : OpenIR.effect.
Context (w : world) (md : Syntax.module) (os : list (list (list line))) {rt : linkage}
    (a : addresses rt (output_lines os)) (ge : genv) (table : imports) (c : function_call).

Context {how : BufferedOrigin.binding}.
Context (root : function_call) (test : BufferedOrigin.buffered c = true).
Local Abbreviation result := (BufferedBase.checked OutsideStep w ge).
Local Abbreviation local_result := (BufferedBase.local OutsideStep w ge).
Definition reply_effect l site xs F W inner k v := exists o t K ro arrays,
  SelectFramed.restored inner k v /\ callers_linked W (outer F) (call_machine inner) v /\
  Z.land (get_reg S8 RAX v) 1 = 0 /\ (exists body, library_payload W K t ro inner v (site_result site) body o) /\
  retained W (outer F) t v K ro arrays /\ lock_state W (bytes v) (tls (outer F)) = released /\
  (forall x, loan F x -> mapped v x = mapped (outer F) x) /\ word_at v (tls (outer F)) = limit (outer F) /\
  returned_slots W F inner v K t /\ holds (registered_frame W) W inner t v K ro arrays /\
  LinkedIR.accepted OutsideStep ge site xs (lc_mem l) o t /\ History.paid w (lc_mem l) t /\
  balance w true c (lc_frame l) (lc_callers l) t /\ SelectLibraryLocals.scoped (waiting_calls l site) (lc_mem l) t /\
  (local_objects (lf_fn (lc_frame l)) <> [] -> SelectLocalPrefix.declarations (site_rest site) <> [] -> forall low n,
    fst (local_space w) <= low -> SelectLocalSpace.room (low,snd (local_space w)) (lc_mem l) n ->
    SelectLocalSpace.room (low,snd (local_space w)) t n).

(** The private caller pushes the return address. The public adapter
    owns the packet and the IR history. We join them at the call,
    then carry the library's result back to the next caller cut. *)
Theorem library_effect (mode : routing a)
    s u pc f st locals label lead rest j cs m fuel pl rc d n sig args xs zs b obj addr :
  let tag := sig in
  let code := output_lines os in let base := call_machine c in let lo := layout_of md in
  let cut := cuts os md in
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
  let run := run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo cut (BufferedBase.either w md os a how OutsideStep ge mode c) c in
  honest w rt -> unique_labels code = true -> stays_on mode lines ->
  (forall start send, label_pc code (SelectLibrarySpan.symbol_for n tag) = Some start ->
    SelectLibrarySpan.send_pc code n tag args start = Some send ->
    let g := (start + List.length (prepare ws alloc))%nat in
    forall x, nth_error code g = Some (ins0 "call" [plt (getter_symbol (name_text n))]) ->
    (S g < List.length code)%nat -> cut (S g) = false -> limit x = limit base -> represents_memory w x m ->
    accessible S64 (stack x-8) x = true -> 8 <= stack x <= stack base -> limit base - stack_slack <= stack x-8 ->
    stack x mod 16 = 0 -> imported w n = true ->
    (forall y, PacketVisit.pair x obj y -> run false l (S g) y) -> run false l g x) ->
  (forall start send, label_pc code (SelectLibrarySpan.symbol_for n tag) = Some start ->
    SelectLibrarySpan.send_pc code n tag args start = Some send ->
    let p := (send + List.length (SelectThunkPacket.setup args))%nat in let k := address_of a (S p) in
    forall t F thread D, BufferedOrigin.generic_ask w md a table c how call b xs m p t F thread D ->
    accessible S64 (stack t-8) t = true -> 8 <= stack t <= stack base -> limit base - stack_slack <= stack t-8 ->
    (forall v, reply_effect l call xs F (rebind w D) (SelectImport.invoke b xs m t k) k v -> run (cut (S p)) l (S p) v) -> run false l p t) ->
  BufferedInvoke.indexed (how:=how) w md os a ge root OutsideStep mode c initial pc u -> active_frame w md os a root s initial u ->
  fuel < 0 -> Fuse.prepared_insts lead = [] -> In (IFunc f) md -> SelectSuspended.call_suffix lf ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> depth rc mod 16 = 0 -> (local_objects f = [] -> locals = []) ->
  home_of (lo_place lo f) rc d ->
  SelectMixed.mixed rc s u (view (lo_place lo f) st) R args xs zs ->
  (exists block, In block (fn_blocks f) /\ In (Call res (Global n) args) (b_insts block)) ->
  table n = Some b -> outside_name md n -> find_fn ge n = None -> external_target ge n = true -> is_free_name n = false ->
  fn_ret (callee b) = Abi.result_ret res -> Abi.call_symbol_signature res args = Some tag -> fast_object w n = None ->
  function_lower w n = Some obj -> generic_header w obj addr -> line_at a addr = None ->
  SelectLibrarySpan.capable tag res args = true ->
  SelectLibrarySpan.check_for os md n tag args rc d = true -> resume = (pc + List.length lines)%nat -> placed_at code pc lines ->
  (forall i, (pc < i < resume)%nat -> cut i = false) -> straight md os resume moves ->
  ordinary_cut os md last -> (forall m st, exists y, SelectDriver.site os md y (resume_at l call m st) last) ->
  run false initial pc u.
Proof.
  intros tag code base lo cut res call body initial l lf ws pop alloc lines resume moves last R run Honest Unique
    LocalCall Getter TransferCall Inv State Neg Skip Member Suffix Plan Ctx Framed Depth Names Home Mixed (block & Block & At) Row Outside Find
    Global Free Ret Sig Object Pin Header Entry Ok Span Len Here Inside Tail Cut Next.
  destruct (SelectLibrarySpan.checked _ _ _ _ _ _ _ Ok Span)
    as (dest & start & send & exit & adapter & srcs & -> & Result & Copies & Label & [Prefix Clear] & Send & [Transfer Quiet] & Bound & Return & Exit & End).
  pose proof (proj1 Inv) as [Facts _ _ Program _ _ Back Anchor _ _ _ Live Bank].
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ test Facts Anchor) as Ready.
  pose proof (BufferedBase.public _ _ _ _ Ready) as G.
  destruct (BufferedBase.lookup _ _ _ _ how _ _ _ Anchor) as (apc & PC0 & Found).
  assert (Lookup : line_at a (caller_pc (call_machine root)) = Some apc) by now rewrite PC0.
  pose proof (BufferedBase.prior _ _ _ _ Ready) as Survive.
  assert (Imports : imported w n = true /\ exists b, function_lower w n = Some b).
  { destruct (BufferedBase.cases _ _ _ G) as [Gen|(h & (Laws & _) & _)].
    - exact (PacketRoot.Generic.initial_import _ _ _ Gen n Outside).
    - exact (BufferedOrigin.imports _ _ _ Laws n Outside). }
  pose proof (BufferedBase.private_root _ _ _ _ Ready) as Pair. pose proof (proj1 Pair) as Less.
  destruct Pair as (_ & _ & T0 & L0 & _). fold base in Less,T0,L0.
  destruct (BufferedBase.limits _ _ _ (BufferedBase.public _ _ _ _ Ready)) as (Low & Apart & _). fold base in Low,Apart.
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
  set (rel := BufferedBase.either w md os a how OutsideStep ge mode c).
  refine (BufferedLibraryTransmit.transmit_effect (how:=how) OutsideStep w md os a ge c root result rel test mode local_result s u pc f st locals label lead rest j cs m fuel pl rc (General dest) n (SelectLibrarySpan.symbol_for n tag) args xs zs start
    LocalCall Honest Inv State Neg Skip Member Suffix Plan Ctx Framed Depth Room Mixed Label Len Here Inside (proj1 Tail) _).
  intros ls entry K ro arrays links Reach Replay Address NZ Sep Frame Saved SP Base Range Aligned Map Bytes Roots Active Current Packet Old New Slots Scan Lock Child Parents Linked Frames All.
  pose proof (local_locations ge lo [] f st locals cs label lead body j m fuel Skip) as Loc.
  pose proof (extend_run _ _ _ _ _ _ (proj1 (proj2 Inv)) (OpenLocated.lift_run _ _ _ _ _ (local_run _ _ _ _ _ Loc))) as Actual.
  unfold SelectLocalState.live,SelectLocalState.used_to in Live. cbn [initial lc_frame lf_at SelectLocalState.remaining] in Live.
  rewrite (SelectFragment.skip_declarations _ _ Skip) in Live.
  fold pop in SP.  fold l cut.
  destruct (chain_bounds _ _ _ _ _ _ Child) as (High & Limit & Thread).
  assert (MapEntry : FixedSender.backed c entry) by (unfold FixedSender.backed; now rewrite Map).
  assert (Floor : limit base - stack_slack <= stack entry-24-alloc-32) by (unfold stack_slack; lia).
  set (p := SelectLibrarySpan.stem n tag).
  fold cut in Clear,Quiet. fold code in Send.
  rewrite (Clear start) by (split; [lia|apply Nat.lt_add_pos_r; apply Nat.lt_0_succ]).
  refine (BufferedGuard.branch (E:=OutsideStep) (result:=result) w md a mode root ge lo l cut rel c apc local_result start ws alloc n (p ++ ".fail")%string sig
    (p ++ ".generic")%string send obj addr zs entry Honest Ready Lookup Pin Header Fits Send
    (history_at _ _ _ _ _ _ _ _ New) Thread Limit ltac:(fold base; lia) (SelectMixed.mixed_fit _ _ _ _ _ _ _ _ Mixed) Packet
    ltac:(change (stack entry + 8 + pop <= stack (call_machine root)); lia) Fit ltac:(change (pop + alloc + 24 <= stack_slack); unfold stack_slack; lia)
    ltac:(lia) ltac:(fold base; lia)
    ltac:(intros q A B; fold base in B; apply (BufferedScan.stack_word _ _ _ _ _ G MapEntry); fold base; lia) Prefix Clear _ _).
  - intros x Line Valid Silent Stack LimitX Mem Page Bounds FloorX.
    apply (Getter start send Label Send x Line Valid Silent ltac:(lia) Mem Page ltac:(lia) ltac:(lia)).
    + rewrite Stack,Zminus_mod,(Zminus_mod (stack entry) 24),Aligned,Align. reflexivity.
    + exact (proj1 Imports).
  - intros v Guard.
  set (at_call := (send + List.length (SelectThunkPacket.setup args))%nat).
  set (after := (send + List.length (SelectNamedSend.lines args))%nat) in *.
  assert (Index : after = S at_call) by (unfold after,at_call,SelectNamedSend.lines; rewrite length_app; cbn [List.length]; lia).
  refine (BufferedLibraryPacket.copies_to_call (E:=OutsideStep) (result:=result) w md a mode root ge lo l cut rel c apc local_result Lookup send entry alloc rc s u _ R _ xs zs n obj
      v Ready Pin _ Guard MapEntry ltac:(unfold stack_slack; lia) ltac:(lia)
      ltac:(fold base; lia) ltac:(fold base; lia) Pack Cells _ _ _).
  all: rewrite SelectLibraryRun.same_lines; fold after; try assumption.
    intros t child Stack Hist RSI LenArgs TLS Sent Page.
    pose proof Sent as (Mid & PC & Saves & MapMid & Same & BX & ThreadMid & _).
    assert (AlignedMid : stack child mod 16 = 8).
    { replace (stack child) with (stack entry - alloc - 32) by lia.
      rewrite Zminus_mod,(Zminus_mod (stack entry) alloc),Aligned,Align. reflexivity. }
    destruct (BufferedPacketFrame.protect w md os a ge c root l call b pl rc s u ls K ro arrays entry child alloc (address_of a after)
      _ xs R (lc_frame initial) Program Facts Ready Survive Honest Reach Replay Frame MapEntry Member Plan Ctx Framed NZ Saved Old Scan Child Parents
      Linked New Lock All (direct_at l call eq_refl) Live Roots Frames ltac:(lia) Bytes Map ltac:(fold base; lia) AlignedMid Cells Sent eq_refl ltac:(intros J Demand lw cap Root; now apply Root) Active)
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
    assert (Ask : BufferedOrigin.generic_ask w md a table c how call b xs m at_call t F thread D).
    { unfold BufferedOrigin.generic_ask. cbn zeta. rewrite <- Index.
      split; [exact Row|]. split; [exact Object|]. split; [exists f,block; auto|]. rewrite RSI.
      split; [exact Pin|]. split; [exact Hist|]. destruct (proj2 Header t m Hist) as (_ & _ & Access & Word).
      split; [exact Access|]. split.
      { unfold SelectLibrary.target. rewrite RSI. change (line_at a (word_at t (obj+8)) = None). rewrite Word. exact Entry. }
      split; [exact (proj1 (placed_cons _ _ _ _ (proj2 (placed_split _ _ _ _ Transfer))))|].
      split; [exact (proj1 (placed_cons _ _ _ _ (proj1 Return)))|]. split.
      { change (limit t <= stack child - 24 + promotion_depth args). unfold promotion_depth. fold pop alloc. lia. }
      exact (conj eq_refl (conj Bound (conj Valid (conj OriginRow (conj Enter Reg))))). }
    pose proof (SelectLibraryRun.same_lines args) as Lines.
    unfold SelectNamedSend.lines in Lines. apply app_inv_tail in Lines. rewrite Lines.
    refine (TransferCall start send Label Send t F thread D Ask Page ltac:(fold base; lia) ltac:(fold base; lia) _).
    fold at_call. rewrite <- Index.
    intros v' (o & m' & K' & ro' & arrays' & (_ & _ & BP & Regs & Top) & Parents' & ClearBit & Payload &
      NewHeap & Lock' & Back' & Limit' & Slots' & Held & Accepted & Paid & Balance & Keep & Space).
    assert (Kind : fn_ret (call_function inner) = result_type rc dest).
    { change (fn_ret (callee b) = result_type rc dest). rewrite Ret. unfold res. destruct dest as [[x|]|x]; reflexivity. }
    rewrite T0 in BX,ThreadMid.
    assert (Mapped : FixedSender.backed c v').
    { exact Back'. }
    assert (RBX : get_reg S64 RBX v' = tls base) by (exact (eq_trans (Regs HRbx ltac:(simpl; auto)) BX)).
    refine (BufferedThunkReturn.receive (OutsideStep:=OutsideStep) (result:=result) (rebind w D) md os a mode root ge rel l after v' exit p rc dest adapter srcs
      inner K' m' ro' o k c apc w local_result Ready Lookup Result Copies Unique Exit Return Mapped RBX ThreadMid Kind ClearBit Payload _).
    intros y BY MY BPY RegY Words Root.
    assert (Control : frame_ready l) by (split; [reflexivity|]; split; [exact Names|]; split; [exact Neg|intros; discriminate]).
    assert (Site : external_site ge (config_of lo l) call) by (split; [reflexivity|]; split; [reflexivity|]; split; [exact Find|now split]).
    destruct (BufferedReceipt.restore_delivery (OutsideStep:=OutsideStep) (result:=result) w md os a ge c root l call b xs o m' t entry s u pl rc ls K ro arrays (General dest) k resume
      v' y (reserved child) K' ro' arrays' Program Ready ChildLinks Reach Replay Control Balance Live Keep Space
      Site (SelectMixed.mixed_values _ _ _ _ _ _ _ _ _ Mixed)
      Accepted Plan Ctx Framed NZ Home eq_refl Frame Back Saved (eq_trans SP Base) ltac:(change (0 <= pop <= stack_slack - 16); unfold stack_slack; lia)
      Saves ThreadMid Head Chain Frames Heap (linked_origins _ _ Honest) Away Valid BY MY (eq_trans BPY BP)
      ltac:(intros r In; rewrite RegY; [exact (Regs r In)|clear - In; destruct r; simpl in In |- *; intuition discriminate]) Top Parents' Words Root
      NewHeap Lock' Mapped Limit' Slots' Held) as [SavedWords Done].
    refine (BufferedReceipt.leave (E:=OutsideStep) local_result w md os a ge c root mode s rc (General dest) pop resume l call exit y initial pc u _ entry child test (proj1 Inv) Actual (proj2 (proj2 Inv)) Paid _ Tail Cut Next End ltac:(lia) ltac:(lia) Address (conj SavedWords Done)).
    intros x X. unfold BufferedFrame.window in X. fold base in X. rewrite Same; [apply Bytes;lia| |lia].
    unfold cc. rewrite T0. intro Hit. apply (proj2 (proj2 (proj1 (proj2 (proj2 (proj2 (proj2 (BufferedBase.limits _ _ _ G)))))) x Hit)). fold base. lia.
Qed. End Buffer.
Variable L : LinkedIR.links.
Definition reply := reply_effect (LinkedIR.E_link_roots extra L).
Definition library_segment := library_effect (LinkedIR.E_link_roots extra L).
End PrivateRoots.
Arguments library_segment {extra} L w md os {rt} a ge table c {how}.
