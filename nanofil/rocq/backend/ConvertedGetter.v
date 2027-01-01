(** A fixed child can read a file-local data object through its [[getter]].
    The getter borrows the public packet's stack. Its result belongs to the
    active frame, even when several callers wait above that frame. *)
From Backend Require BufferedAccess ConvertedCut ConvertedChild BufferedBase BufferedScan FixedSender SelectPollFrame.
From Backend Require SelectAuxGetter SelectAuxKeep SelectAuxOrigin SelectMapOrigin SelectMapStack.
From Stdlib Require List Bool String ZArith Lia Relations.
From Nanofil Require Term Syntax Maps Values Memory Semantics.
From Backend Require SelectFootprint Asm Plan Layout Regs EmitData Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow.
From Backend Require Amd64Procedure Amd64ProcedureLoop Amd64GetterLayout Amd64GetterCache Amd64GetterCold Amd64Checks.
From Backend Require Amd64NativeHeap Amd64File Amd64AuditDecode Amd64LoopGuard Amd64AuditTransfer Amd64AuditRegisters.
From Backend Require Amd64Labels Amd64AuditCompiler Amd64Compiled Amd64StaticUsesLines Located LocatedAllocation Gimso.
From Backend Require SelectTerms SelectRep SelectRuntime SelectRetained SelectFile SelectFragment SelectReturn SelectCall.
From Backend Require SelectDriver SelectStack SelectGetter SelectHelper SelectCold SelectGetterCall SelectGetterFrame.
From Backend Require SelectInv SelectCopy SelectRuntimePoll SelectCollect SelectPoll SelectFunctionGet SelectGetterForm.
From Backend Require SelectMap SelectMapHelper SelectMoves SelectRouting BufferedPins BufferedFrame BufferedOrigin.
From Backend Require RootSaved RootCarry RootKind RootScan PacketRoot PacketTransfer ColdOrigin ProviderRoot BufferedLane.
From Backend Require BufferedPollPrepare RootPollLines BufferEntry Amd64Asm Amd64AuditDecodeProof Amd64AuditEffect.
From Backend Require Amd64EmitStack Amd64Poll SelectRoutes SelectPollRoots SelectPollStep SelectContext FunctionImage.
From Backend Require SelectWeak SelectGetterRoots BufferBody LocalGetterFacts LocalGetterCall SelectGetterRun RootLoan.
From Backend Require ProviderLoan SelectRun SelectMapKeep ConvertedInvoke ConvertedLive ConvertedScalar ConvertedDelivery.
From Backend Require RemoteSnapshot RemoteReplay MissEntry DirectGetter DirectProvider BufferedItems BufferedUpdate.
From Backend Require FixedPublic LocatedCuts SelectAllocForm SelectMapLocal SelectLocalHeapWrite SelectLocalKeep SelectLocalState.
From Backend Require RootPointerHomes RootPush.
From Nanofil Require Dominance.
From Backend Require Fuse Amd64AllocatedHome LocatedTyped EmitInst SelectScalar Emit Amd64EmitListing SelectLayout.
From Backend Require Amd64Survives SelectLoadForm SelectWindows SelectLoad SelectLet SelectCompare LocatedNeed SelectTyped.
From Backend Require SelectGetterSetup SelectGetterResult SelectLiveness SelectPointerFrame.

Section Collect.
(** A [[getter]] may collect objects that the caller still retains
    but no longer needs. The stack map and the caller's local objects
    must remain valid when only the traced objects survive. *)
Import List Bool String ZArith Lia Relations.
Import Term Syntax Maps Values Memory Semantics.
Import SelectFootprint Asm Plan Layout Regs EmitData Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64GetterLayout Amd64GetterCache Amd64GetterCold
  Amd64Checks Amd64NativeHeap Amd64File Amd64AuditDecode Amd64LoopGuard Amd64AuditTransfer
  Amd64AuditRegisters Amd64Labels Amd64AuditCompiler Amd64Compiled Amd64StaticUsesLines Located LocatedAllocation
  Gimso SelectTerms SelectRep SelectRuntime SelectRetained SelectFile SelectFragment SelectReturn SelectCall
  SelectDriver SelectStack SelectGetter SelectHelper SelectCold SelectGetterCall SelectGetterFrame
  SelectInv SelectCopy SelectRuntimePoll SelectCollect SelectPoll SelectFunctionGet SelectGetterForm SelectMap SelectMapHelper SelectMoves.
Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Theorem collect_entry w md os {rt} (a : addresses rt (output_lines os)) c inner s l u (K : tracked) ro arrays pl rc :
  let outer := call_machine c in let f := lf_fn (lc_frame l) in let m := lc_mem l in
  let sy := Abi.module_symbols md in let pm := function_placement sy f in
  let small := scanned w K u (passed u) m in
  validated md -> honest w rt -> BufferedAccess.setup w md c inner -> In (IFunc f) md ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  SelectPollFrame.check pm rc = true -> active_frame w md os a inner s l u ->
  FixedSender.backed c u -> retained_on w md c l u K ro arrays -> mapped_slots w outer K m u ->
  lock_state w (bytes u) (tls outer) = released -> tls u = tls s ->
  symbol_address rt (origin_label (name_text (fn_name f)) "c") = Some (reg64_at u RSI) ->
  limit outer <= stack u -> top u <> 0 -> top u + 16 <= stack s -> rooted w small u (passed u) m ->
  entry_roots w c l small u /\ mapped_slots w outer small m u /\
  ((forall b, lf_at (lc_frame l) <> Enter b None) -> SelectLocalState.live w md c l u ->
    local_roots w md c l u K ro -> local_roots w md c l u small ro).
Proof.
  intros outer f m sy pm small Valid H Setup Fn Plan Ctx Check State Map Heap Scanned Free TLS Symbol Range NZ End Roots.
  pose proof (BufferedAccess.public _ _ _ _ Setup) as Ready.
  pose proof (BufferedAccess.preserve _ _ _ Ready) as Preserve.
  pose proof (proj1 (BufferedAccess.private_root _ _ _ _ Setup)) as Below.
  destruct (BufferedAccess.private_root _ _ _ _ Setup) as (_ & _ & T & Lim & Top & _).
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Parents).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & Thread).
  destruct (here _ _ _ _ _ _ _ _ State) as (pl' & rc' & P & C & Body).
  fold sy f in P,C. rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
  pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
  fold outer in Below,T,Lim,Top. pose proof (linked_origins _ _ H) as Origins.
  assert (Framed : rc_framed rc = true) by (unfold SelectPollFrame.check in Check; rewrite !andb_true_iff in Check; tauto).
  pose proof (body_frame _ _ _ _ _ Body) as Frame.
  assert (Low : stack u <= top u).
  { rewrite (proj1 (previous _ _ _ Frame Framed TLS)), (proj1 (proj2 Frame)).
    pose proof (proj1 (exit_link _ _ _ Area Framed)). unfold frame_link,at_slot. lia. }
  assert (Passed : passed u = reg64_at u RSI).
  { pose proof (BufferedScan.origins_access _ _ _ Ready) as Tables.
    destruct (proj1 Tables f Fn "c" ltac:(now left)) as (o & info & InTable & _).
    pose proof (proj1 (Origins _ _ _ _ InTable)) as Addr.
    rewrite Symbol in Addr. injection Addr as <-. unfold passed.
    assert (Listed : listed w (reg64_at u RSI) info) by (exists (Some (name_text (fn_name f),"c")); exact InTable).
    pose proof (proj1 (proj1 (proj2 Tables) _ _ Listed)) as Nonzero.
    apply Z.eqb_neq in Nonzero. now rewrite Nonzero. }
  rewrite <- Passed in Symbol.
  pose proof (proj1 (BufferedScan.active_shape_access w md os rt a inner c s l u K ro arrays Valid Setup Origins Map Fn State Heap (proj1 Scanned))) as Shape.
  assert (Head : top_link outer u = top u) by (unfold top_link; rewrite <- T,<- Thread,<- TLS; reflexivity).
  split.
  2: { exact (collect_map_by w md os rt a c inner s l u u K ro arrays pl rc "c" (passed u) Valid Preserve Origins T Shape Fn Plan Ctx Framed State Heap Scanned (eq_sym Head) eq_refl eq_refl ltac:(right;now left) Symbol). }
  assert (Entry : entry_roots w c l small u).
  { split; [exact (eq_trans TLS (eq_trans Thread T))|]. split; [exact Free|]. split; [exact Low|]. split.
    - unfold reg64_at. rewrite (proj1 Frame). split; [lia|].
      rewrite Z.sub_add. fold outer. lia.
    - split; [eapply bounds; [exact (links _ _ _ _ _ _ _ _ State)|exact High|exact Frame|exact Framed|exact TLS|exact Low|lia]|].
      split.
      { pose proof (active_prefix inner _ _ _ _ _ _ Chain Frame Framed (eq_trans TLS Thread) ltac:(lia) NZ ltac:(lia)) as Pre.
        assert (Saved : top (call_machine inner) = top outer).
        { change (top_link (call_machine inner) (call_machine inner) = top_link outer outer). unfold top_link. now rewrite T. }
        unfold helper_prefix in Pre |- *. cbv zeta in Pre |- *. fold outer.
        unfold top_link in Pre |- *. rewrite T,Saved in Pre. destruct Pre as (_ & Ne & Bound & Prefix).
        split; [lia|]. split; [exact Ne|]. split; [lia|exact Prefix]. }
      split; [|exact Roots].
      pose proof (metadata_at _ _ _ _ _ _ _ _ Heap) as Meta.
      destruct (current_origin _ _ _ _ _ _ _ _ State _ _ Plan Ctx Framed) as (old & Which & Addr).
      rewrite <- (proj1 (previous _ _ _ Frame Framed TLS)) in Addr.
      pose proof (BufferedScan.loaded_origin_access _ _ _ _ _ _ _ _ _ Ready Origins Meta Fn Plan Which Addr) as Old.
      pose proof (BufferedScan.loaded_origin_access _ _ _ _ _ _ _ "c"%string _ Ready Origins Meta Fn Plan (or_intror (or_introl eq_refl)) Symbol) as New.
      split; [exact (SelectAuxGetter.agree_loaded _ _ _ _ _ New Old)|].
      destruct Scanned as (_ & Words & Arrays). fold outer in Shape. rewrite Head in Shape,Words,Arrays.
      pose proof (proj1 (SelectAuxOrigin.switch_aux _ _ _ _ _ _ _ _ _ Old New Arrays)) as Rows.
      pose proof (proj2 (proj1 (SelectMapOrigin.switch_origin _ _ _ _ _ _ _ _ _ _ Old New (conj Shape Words)))) as Seen.
      intros p o Path. split.
      + apply SelectMapStack.split_chain in Path; [|exact NZ]. destruct Path as [[-> _]|Prior]; [lia|].
        unfold SelectMapStack.prior_origin in Prior. rewrite (proj2 (previous _ _ _ Frame Framed TLS)) in Prior.
        pose proof (proj1 (links _ _ _ _ _ _ _ _ State _ _ Prior)). lia.
      + destruct (Seen _ _ Path) as (_ & _ & _ & _ & _ & _ & Listed & _).
        split; [exact Listed|]. intros i I. destruct (proj2 (Rows _ _ Path) i I) as (Good & Apart & _).
        split; [exact Listed|]. split; [exact I|]. split; [eapply SelectAuxKeep.lower_floor; [|exact Good]; fold outer; lia|exact Apart]. }
  exact Entry.
Qed.
End Collect.

Section ScanGetter.
(** A [[getter]] can run the collector before it returns a pointer.
    The caller supplies its own stack map because the getter does
    not add a link to the chain of frames. *)
Import List Bool String ZArith Lia Relations.
Import Term Syntax Maps Values Memory Semantics.
Import SelectFootprint Asm Plan Layout Regs EmitData Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64GetterLayout Amd64GetterCache Amd64GetterCold
  Amd64Checks Amd64NativeHeap Amd64File Amd64AuditDecode Amd64LoopGuard Amd64AuditTransfer
  Amd64AuditRegisters Amd64Labels Amd64AuditCompiler Amd64Compiled Amd64StaticUsesLines Located LocatedAllocation
  Gimso SelectTerms SelectRep SelectRuntime SelectRetained SelectFile SelectFragment SelectReturn SelectCall
  SelectDriver SelectStack SelectGetter SelectHelper SelectCold SelectGetterCall SelectGetterFrame
  SelectInv SelectCopy SelectRuntimePoll SelectCollect SelectPoll SelectFunctionGet SelectGetterForm SelectMap SelectMapHelper SelectMoves.
Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Theorem scan_getter w md os {rt} (a : addresses rt (output_lines os)) c inner s l u (K : tracked) ro arrays pl rc :
  let outer := call_machine c in let f := lf_fn (lc_frame l) in let m := lc_mem l in
  let sy := Abi.module_symbols md in let pm := function_placement sy f in
  let small := scanned w K u (passed u) m in
  validated md -> plain_module md -> no_dropped_reads md -> honest w rt ->
  BufferedAccess.setup w md c inner -> In (IFunc f) md ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  SelectPollFrame.check pm rc = true -> active_frame w md os a inner s l u ->
  FixedSender.backed c u -> retained_on w md c l u K ro arrays -> mapped_slots w outer K m u ->
  demands w md K m ro u (lc_frame l) (get_reg S64 RBP u) [] -> suspended_demands w md c l u K ro ->
  lock_state w (bytes u) (tls outer) = released -> tls u = tls s ->
  symbol_address rt (origin_label (name_text (fn_name f)) "c") = Some (reg64_at u RSI) ->
  passed u = reg64_at u RSI /\ limit outer <= stack u <= stack s /\ stack u mod 16 = 0 /\ protected pm rc s u /\ top u <> 0 /\
  top u + 16 <= stack s /\ retained_on w md c l u small ro arrays /\
  demands w md small m ro u (lc_frame l) (get_reg S64 RBP u) [] /\
  suspended_demands w md c l u small ro /\ entry_roots w c l small u /\ mapped_slots w outer small m u /\
  ((forall b, lf_at (lc_frame l) <> Enter b None) -> SelectLocalState.live w md c l u ->
    local_roots w md c l u K ro -> local_roots w md c l u small ro).
Proof.
  intros outer f m sy pm small Valid Plain Reads H Setup Fn Plan Ctx Check State Map Heap Scanned Live Wait Free TLS Symbol.
  pose proof (BufferedAccess.public _ _ _ _ Setup) as Ready.
  pose proof (BufferedAccess.preserve _ _ _ Ready) as Preserve.
  pose proof (proj1 (BufferedAccess.private_root _ _ _ _ Setup)) as Below.
  destruct (BufferedAccess.private_root _ _ _ _ Setup) as (_ & _ & T & Lim & Top & _).
  destruct (BufferedAccess.limits _ _ _ Ready) as (_ & Apart & _).
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Parents).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & Thread).
  destruct (here _ _ _ _ _ _ _ _ State) as (pl' & rc' & P & C & Body).
  fold sy f in P,C. rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
  pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
  fold outer in Below,T,Lim,Top,Apart.
  destruct (SelectPollFrame.slow_frame_by outer pm rc s _ u Apart
    (fun p => BufferedScan.stack_word_access _ _ _ outer p Ready ltac:(intros x X; reflexivity))
    Check Area Body ltac:(lia) ltac:(lia) ltac:(lia) (entry_aligned _ _ _ _ _ _ _ _ State) TLS)
    as (Range & Align & Protect & NZ & _ & _ & End & _).
  assert (Framed : rc_framed rc = true) by (unfold SelectPollFrame.check in Check; rewrite !andb_true_iff in Check; tauto).
  assert (Saved : top (call_machine inner) = top outer).
  { change (top_link (call_machine inner) (call_machine inner) = top_link outer outer). unfold top_link. now rewrite T. }
  assert (Same : forall R, suspended_demands w md c l u R ro <-> suspended_demands w md inner l u R ro).
  { intro R. unfold suspended_demands. cbv zeta. fold outer. unfold top_link in *. now rewrite T,Top. }
  apply Same in Wait.
  pose proof (waiting_at _ _ _ _ _ _ _ _ _ Chain (here _ _ _ _ _ _ _ _ State) Parents Wait) as All.
  assert (Passed : passed u = reg64_at u RSI).
  { pose proof (BufferedScan.origins_access _ _ _ Ready) as Tables.
    destruct (proj1 Tables f Fn "c" ltac:(now left)) as (o & info & InTable & _).
    pose proof (proj1 (linked_origins _ _ H _ _ _ _ InTable)) as Addr.
    rewrite Symbol in Addr. injection Addr as <-. unfold passed.
    assert (Listed : listed w (reg64_at u RSI) info) by (exists (Some (name_text (fn_name f),"c")); exact InTable).
    pose proof (proj1 (proj1 (proj2 Tables) _ _ Listed)) as Nonzero.
    apply Z.eqb_neq in Nonzero. now rewrite Nonzero. }
  assert (Frozen : forall i, pins (registered_frame w) i -> frozen (private (registered_frame w)) outer (addr i)).
  { exact (BufferedPins.frozen_at_access _ _ _ Ready). }
  destruct (collect_frame_by w md rt c inner l s u ls (passed u) "c" pl rc K ro arrays (lf_store (lc_frame l))
    Valid Plain Reads Preserve H Frozen (BufferedScan.frozen_handles_access _ _ _ Ready)
    ltac:(intros p Low Up; apply (BufferedScan.stack_word_access _ _ _ u p Ready Map); fold outer; lia)
    T Saved Chain Parents ltac:(lia) TLS NZ Fn Plan Ctx Framed Body ltac:(right;now left) ltac:(now rewrite Passed)
    Heap Live (proj2 (proj2 Scanned)) All) as (Kept & Roots & Now & Older).
  split; [exact Passed|]. split; [exact Range|]. split; [exact Align|]. split; [exact Protect|]. split; [exact NZ|]. split; [lia|].
  split; [exact Kept|]. split; [exact Now|]. split.
  - apply Same. exact (waiting_intro _ _ _ _ _ _ _ _ _ Chain (here _ _ _ _ _ _ _ _ State) Older).
  - exact (collect_entry _ _ _ a c inner s l u K ro arrays pl rc Valid H Setup Fn Plan Ctx Check State Map Heap Scanned Free TLS Symbol (proj1 Range) NZ ltac:(lia) Roots).
Qed.
End ScanGetter.

Section After.
(** A [[getter]] can change the active origin word. The adapter's
    saved registers lie above that word, inside the public loan.
    We recover the private frame and the public map after the call. *)
Import List String ZArith Lia.
Import Term Syntax Values Memory Semantics.
Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64File Amd64AuditCompiler Amd64StaticUsesLines Located LocatedAllocation Gimso SelectTerms SelectRep
  SelectStack SelectInv SelectDriver SelectReturn SelectRuntime SelectRetained SelectRuntimePoll
  SelectPoll SelectGetter SelectHelper SelectCold SelectCopy SelectMap SelectGetterFrame.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma restrict_loan w md c inner u t : BufferedAccess.setup w md c inner ->
  intact w (PacketTransfer.physical c) u t -> intact w inner u t.
Proof.
  intros Setup [Regs Top Limit Links Map Bytes Meta Rows Arrays].
  pose proof (proj1 (BufferedAccess.private_root _ _ _ _ Setup)) as Below.
  destruct (BufferedAccess.private_root _ _ _ _ Setup) as (_ & _ & TLS & _).
  assert (Part : forall x, lent inner x -> lent (PacketTransfer.physical c) x).
  { intros x X. pose proof (BufferedPins.subloan_access _ _ _ _ Setup _ X) as L. unfold BufferedOrigin.lent in L. now rewrite (proj1 (BufferedAccess.public _ _ _ _ Setup)) in L. }
  cbn [PacketTransfer.physical call_machine] in Top,Limit,Bytes,Arrays.
  constructor; try assumption.
  - unfold top_link. now rewrite TLS.
  - now rewrite TLS.
  - intros x X. now apply Map,Part.
  - rewrite TLS. intros x [X High]. apply Bytes. split; [now apply Part|lia].
  - now rewrite TLS.
Qed.

Theorem getter_returned {ys : list Values.word} w md os rt (a : addresses rt (output_lines os)) c inner s f st locals cs b ins j m fuel u t pl rc ls K ro K' ro' original arrays :
  let base := call_machine c in let sy := Abi.module_symbols md in let pm := function_placement sy f in
  let l := at_inst f st locals cs b ins j m fuel in
  let next := at_inst f (after_poll st t) locals cs b ins j m fuel in
  validated md -> BufferedAccess.setup w md c inner -> origin_links w rt -> In (IFunc f) md ->
  ConvertedCut.anchor w md os a c ys inner u -> retained_on w md c l u K ro arrays -> mapped_slots w base K m u ->
  active_frame w md os a inner s l u -> FixedSender.backed c u -> chain md (call_machine inner) cs s u ls ->
  Forall2 (SelectSuspended.caller md rt u) cs ls -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  rc_framed rc = true -> body pm rc s st u -> protected pm rc s u -> top u <> 0 ->
  stack u <= top u -> top u+16 <= stack s -> limit base <= stack u ->
  intact w (PacketTransfer.physical c) u t -> (word_at t (top u+8) = word_at u (top u+8) \/
    symbol_address rt (origin_label (name_text (fn_name f)) "c") = Some (word_at t (top u+8))) ->
  growth m K K' ro ro' ->
  demands w md K m ro u (with_store (lc_frame l) original) (get_reg S64 RBP u) [] -> waiting_all w md K m ro u cs ls ->
  ConvertedCut.anchor w md os a c ys inner t /\ FixedSender.backed c t /\ active_frame w md os a inner s next t /\
  suspended_demands w md c next t K' ro' /\
  demands w md K' m ro' t (with_store (lc_frame l) original) (get_reg S64 RBP t) [] /\ mapped_slots w base K' m t.
Proof.
  intros base sy pm l next Valid Setup Origins Fn Anchor Heap Scanned State Map Chain Parents Plan Ctx Framed Body Protect NZ Low Limit Room Keep Origin Grow Active Wait.
  pose proof (BufferedAccess.public _ _ _ _ Setup) as Ready.
  pose proof (proj1 (BufferedAccess.private_root _ _ _ _ Setup)) as Below.
  destruct (BufferedAccess.private_root _ _ _ _ Setup) as (_ & _ & TLS & Bound & Top & _).
  pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)) as High.
  destruct (BufferedAccess.limits _ _ _ Ready) as (_ & Apart & _).
  fold base in TLS,Bound,Top,Below,Apart. unfold stack_slack in Apart.
  assert (Head : top (call_machine inner) = top base).
  { change (top_link (call_machine inner) (call_machine inner) = top_link base base). unfold top_link. now rewrite TLS. }
  assert (Back : FixedSender.backed c t).
  { intros x X. rewrite (intact_maps _ _ _ _ Keep x ltac:(unfold BufferedOrigin.lent in X; now rewrite (proj1 Ready) in X)). now apply Map. }
  split.
  - eapply ConvertedChild.keep; [exact Anchor|]. intros x X. fold base in X.
    apply (intact_stack _ _ _ _ Keep); change (call_machine (PacketTransfer.physical c)) with base; fold base in X.
    + split; [apply lent_stack; change (call_machine (PacketTransfer.physical c)) with base; unfold stack_slack; lia|lia].
    + lia.
    + lia.
    + lia.
  - split; [exact Back|].
    pose proof (BufferedAccess.preserve _ _ _ Ready) as Preserve.
    exact (proj2 (returned_by w md os rt a inner c s f st locals cs b ins j m fuel u t pl rc ls K ro K' ro' original arrays
      Preserve Origins Fn TLS Head (Z.lt_le_incl _ _ Below)
      (proj1 (BufferedScan.active_shape_access w md os rt a inner c s l u K ro arrays Valid Setup Origins Map Fn State Heap (proj1 Scanned)))
      (BufferedScan.stack_word_access w md c t (top u+8) Ready Back ltac:(fold base; unfold stack_slack; lia) ltac:(fold base; lia))
      Heap Scanned State (BufferedPins.backing_access _ _ _ _ Setup _ Map) Chain Parents Plan Ctx Framed Body Protect NZ Low Limit
      ltac:(lia) ltac:(lia) (restrict_loan _ _ _ _ _ _ Setup Keep) Origin (intact_meta _ _ _ _ Keep) Grow Active Wait)).
Qed.
End After.

Section GetSetup.
(** A [[getter]] needs to know which thread called it and where that
    thread keeps its pointers. The caller passes the thread pointer
    and an [[origin]] without overwriting any live registers. *)
Import List String ZArith Lia Relations.
Import Term Syntax Values Memory Semantics.
Import Asm Plan Layout Regs EmitData Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditEffect Amd64EmitStack Amd64File
  Amd64Poll Amd64Checks Amd64AuditRegisters Amd64AuditTransfer Amd64AuditCompiler Amd64StaticUsesLines
  Located LocatedAllocation Gimso SelectTerms SelectRep SelectFile SelectDriver SelectRuntime SelectRuntimePoll
  SelectRetained SelectStack SelectInv SelectRoutes SelectPoll SelectPollRoots SelectPollStep SelectFragment.
Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Theorem converted_setup {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt os} (a : addresses rt (output_lines os)) ge (mode : routing a) rep c inner pc u
    w md K ro arrays s l pl rc loc target d :
  let sy := Abi.module_symbols md in let f := lf_fn (lc_frame l) in let pm := function_placement sy f in
  let thread := tls (call_machine c) in let v := set_reg S64 RSI loc (set_reg S64 RDI thread u) in
  let cut := cuts os md in let run := run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge (layout_of md) cut rep c in
  BufferedAccess.setup w md c inner -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  SelectPollFrame.check pm rc = true -> active_frame w md os a inner s l u -> FixedSender.backed c u ->
  demands w md K (lc_mem l) ro u (lc_frame l) (get_reg S64 RBP u) [] -> suspended_demands w md c l u K ro ->
  retained_on w md c l u K ro arrays -> symbol_address rt (origin_label (cx_name (rc_cx rc)) "c") = Some loc ->
  0 <= loc < size_modulus S64 -> reaches mode c pc u -> placed_at (output_lines os) pc (rgetter_call rc target d) ->
  cut (S pc) = false -> cut (S (S pc)) = false ->
  (active_frame w md os a inner s l v -> FixedSender.backed c v ->
    demands w md K (lc_mem l) ro v (lc_frame l) (get_reg S64 RBP v) [] -> suspended_demands w md c l v K ro ->
    retained_on w md c l v K ro arrays -> tls v = tls s ->
    symbol_address rt (origin_label (name_text (fn_name f)) "c") = Some (reg64_at v RSI) ->
    reaches mode c (S (S pc)) v ->
    placed_at (output_lines os) (S (S pc)) (ins0 "call" [target] :: ins "mov" "q" [reg "rdx";reg "rcx"] :: rflight_store rc d) ->
    run false l (S (S pc)) v) -> run false l pc u.
Proof.
  intros sy f pm thread v cut run Ready Plan Ctx Test State Map Live Wait Heap Symbol Size Reach Here Open More Done.
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Parents).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & TLS).
  destruct (here _ _ _ _ _ _ _ _ State) as (pl' & rc' & P & C & Body).
  fold sy f in P,C. rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
  pose proof (BufferedAccess.preserve _ _ _ (BufferedAccess.public _ _ _ _ Ready)) as Preserve.
  pose proof (proj1 (BufferedAccess.private_root _ _ _ _ Ready)) as Below.
  destruct (BufferedAccess.private_root _ _ _ _ Ready) as (_ & _ & T & Lim & Top & _).
  assert (Swap : forall z, suspended_demands w md c l z K ro <-> suspended_demands w md inner l z K ro).
  { intros. unfold suspended_demands. cbv zeta. unfold top_link in Top |- *. now rewrite T,Top. }
  apply Swap in Wait. rewrite T in TLS. rewrite Lim in Limit.
  pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
  destruct (BufferedPollPrepare.flags_access w md c inner pm rc s _ u (lc_mem l) Ready Map Test Area Body ltac:(lia) Limit TLS)
    as (off & Slot & Fit & _ & Safe & Access & Word & _).
  unfold rgetter_call,slot_load,with_slot in Here. rewrite Slot in Here. cbn [app] in Here.
  destruct (placed_cons _ _ _ _ Here) as [Load Rest]. destruct (placed_cons _ _ _ _ Rest) as [Lea Tail].
  eapply RootPollLines.advance_by with (i:=Ordinary (ILoad S64 (mkAddress RBP (-off)) RDI));
    [exact Reach|exact Load|apply ordinary_here; discriminate|exact (f_equal (option_map Basic) (decode_stack_load off "rdi" RDI Fit eq_refl))|reflexivity| |].
  - intros p n r E. injection E as <- <- <-. exact Safe.
  - intro h. exists None,(S pc),(set_reg S64 RDI thread u). split.
    { cbn [audit_step Amd64Step.step]. rewrite Access. unfold word_at in Word. now rewrite Word. }
    split; [reflexivity|]. intro R. exists l. split; [apply rt_refl|rewrite Open].
    eapply RootPollLines.advance_by with (i:=Rip (origin_label (cx_name (rc_cx rc)) "c") RSI);
      [exact R|exact Lea|apply ordinary_here; discriminate|reflexivity|reflexivity|discriminate|].
    intro h'. cbn [audit_step]. rewrite Symbol. do 3 eexists. split; [reflexivity|]. split; [reflexivity|].
    intro At. exists l. split; [apply rt_refl|rewrite More].
    assert (After : SelectRep.active md s l v).
    { exists pl,rc. split; [exact Plan|]. split; [exact Ctx|].
      destruct (setup_frame _ _ _ _ _ h thread loc (body_homes _ _ _ _ _ Body) (body_frame _ _ _ _ _ Body))
        as (_ & _ & Homes & Frame). constructor; [exact Homes|exact Frame]. }
    apply Done; [|exact Map| | | | | |exact At|exact Tail].
    + eapply BufferedLane.keep_access; [exact Ready|exact State|exact After|reflexivity|reflexivity|reflexivity|unfold local_bytes; intros; reflexivity].
    + exact (same_demands _ _ _ _ _ u v _ eq_refl eq_refl eq_refl Live).
    + apply Swap. eapply waiting_intro; [exact (chain_bytes _ _ _ _ _ _ v Chain eq_refl)|exact After|].
      eapply waiting_change; [exact Chain|exact (waiting_at _ _ _ _ _ _ _ _ _ Chain (here _ _ _ _ _ _ _ _ State) Parents Wait)|
        reflexivity|apply same_rows|intros; split; reflexivity|intros; reflexivity].
    + eapply retained_change_by; [exact Preserve|exact Heap|reflexivity|intros; split; reflexivity].
    + rewrite TLS. change (get_reg S64 RDI (set_reg S64 RDI thread u) = thread).
      rewrite get_set_reg_same by easy. apply wrap_small,get_reg_range.
    + rewrite (context_name _ _ _ _ Plan Ctx) in Symbol. unfold reg64_at,v. rewrite get_set_reg_same by easy.
      now rewrite wrap_small by assumption.
Qed.
End GetSetup.

Section GetCore.
(** A [[getter]] returns an address and its lower bound. The caller
    uses the same result moves whether it called a local definition,
    a runtime helper or another compiled file. *)
Import List String ZArith.
Import Term Syntax Values Memory Semantics.
Import Asm Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64ProcedureLoop
  Amd64File Amd64Labels Amd64AuditCompiler Amd64Compiled Amd64AuditRegisters Amd64AuditTransfer Located Gimso SelectTerms SelectRep
  SelectRuntime SelectRetained SelectDriver SelectGetterForm SelectGetterRoots SelectRouting SelectCold.
Import ListNotations.
Local Open Scope Z_scope.

Definition getter_core (E : OpenIR.effect) (result : FileCall.exit_contract) w md os {rt}
    (a : addresses rt (output_lines os)) ge (mode : routing a) c n (remote : bool) :=
  forall rep l pc u K ro arrays,
  let s := call_machine c in let line := ins0 "call" [get_operand remote n] in
  let run := run_by mode (OutsideStep:=E) BufferEntry.owned result ge (layout_of md) (cuts os md) rep c in
  validated md -> force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  environment_of md rt ge -> honest w rt -> BufferedAccess.ready w md c ->
  returns_outside a c /\ BufferedBase.support w md os a mode c ->
  reaches mode c pc u -> nth_error (output_lines os) pc = Some line -> (S pc < List.length (output_lines os))%nat ->
  FunctionImage.room c u -> retained_on w md c l u K ro arrays -> entry_roots w c l K u ->
  (forall t, kept_regs u t caller_saved -> mapped t = mapped u ->
    (forall x, ~ (limit s - stack_slack <= x < stack u) -> bytes t x = bytes u x) -> intact w (PacketTransfer.physical c) u t) ->
  (forall t, getter_return w md ge (PacketTransfer.physical c) n u l K ro t -> run (cuts os md (S pc)) l (S pc) t) ->
  run false l pc u.

Definition local_rule := forall E result w md os rt (a : addresses rt (output_lines os)) ge mode c n,
  SelectWeak.object_value w md ge n ->
  (forall dst u, label_pc (output_lines os) (getter_symbol (name_text n)) = Some dst ->
    (dst < List.length (output_lines os))%nat -> stays mode (ins0 "call" [get_operand false n]) u) ->
  getter_core E result w md os a ge mode c n false.
End GetCore.

Section LocalGetterRow.
(** A private body can call a [[getter]] in the same file. The getter
    borrows the adapter's physical stack, but the runtime grants access
    only along a path from the public entry. We return to that path as
    soon as the getter returns its pointer. *)
Import List String Bool ZArith Lia.
Import Term Syntax Values Memory Semantics.
Import Asm Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64ProcedureLoop
  Amd64File Amd64Labels Amd64AuditCompiler Amd64Compiled Amd64AuditRegisters Amd64AuditTransfer Located Gimso SelectTerms SelectRep
  SelectRuntime SelectRetained SelectDriver SelectGetterForm SelectGetterRoots SelectRouting SelectCold.
Import ListNotations.
Local Open Scope Z_scope.

Lemma physical_facts w md c : BufferedAccess.ready w md c -> LocalGetterFacts.facts w md (PacketTransfer.physical c).
Proof.
  intro R. destruct (proj2 (proj2 (proj2 (proj2 R)))) as [G|[Label Body]].
  - exact (LocalGetterFacts.physical _ _ _ G).
  - constructor; [destruct (BufferedAccess.preserve _ _ _ R); constructor; assumption|exact (BufferedPins.away_access _ _ _ R)|exact (proj1 (BufferedAccess.limits _ _ _ R))|].
    destruct (BufferBody.caches _ _ _ Body) as [Tables Cache]. split; [exact Tables|].
    intros n g flag Row x Range. destruct (Cache n g flag Row x Range) as [Away Reserved].
    split; [|exact Reserved]. intro Loan. apply Away,(BufferEntry.buffer_loan _ Label).
    change (limit (call_machine c) - stack_slack <= x < stack (call_machine c) + 8 + 8 * 0 \/ tls (call_machine c) <= x < tls (call_machine c) + 24 \/ cc (call_machine c) x) in Loan.
    now rewrite Z.mul_0_r,Z.add_0_r in Loan.
Qed.
Theorem local_getter : local_rule.
Proof.
  intros E result w md os rt a ge mode c n Obj Route rep l pc u K ro arrays s line run
    Valid Built Labels Env H Ready [Out Support] Reach Call Size (Range & Align & Limit & Low & Sep & Map) Heap Roots Keep Next.
  fold s in Range,Low,Sep.
  set (d := PacketTransfer.physical c).
  set (path := RootLoan.restricted a mode c).
  assert (Services : services path w md d).
  { pose proof (proj1 Ready) as Test.
    unfold BufferedBase.support, BufferedOrigin.lender in Support. rewrite Test in Support.
    intros p x name v m Honest Comp Outside (Need & Prefix & Stay) At [Direct|(addr & Decode & Access & Bad & _)].
    - refine (Support p x name v m Honest Comp Outside _ At (or_introl Direct)).
      exact (service_here mode w c p v x (Prefix eq_refl eq_refl) At (Stay x At) Need).
    - contradiction. }
  destruct (SelectGetterRun.local_label w md os ge n Built Labels Obj) as (dst & Label & Bound).
  refine (RootLoan.transfer a mode E result ge (layout_of md) c (cuts os md) rep
    (LocalGetterCall.stop (cuts os md) pc) _ false l pc u _).
  - intros j Off. now apply orb_false_iff in Off as [Off _].
  - refine (LocalGetterCall.getter_call_run_by a d ge (layout_of md) path _ l pc u w md K ro arrays n
      (Route dst u Label Bound) Built Labels Env H (physical_facts _ _ _ Ready) (conj Out Services)
      Obj (ProviderLoan.retained _ _ _ _ _ _ _ _ Heap) Roots _ Call Size _ _ Align _ (Map 8 _) (Map 16 _) _).
    + intros _ _. exact Reach.
    + change (16 <= stack u <= stack s). lia.
    + change (limit s - 16 <= stack u). lia.
    + change (stack s+8 <= tls s \/ tls s+24 <= stack u-16). lia.
    + now left.
    + right. now left.
    + intros t b cap K' ro' arr Lookup Intact Origin Free X Y Grow After Home.
      unfold LocalGetterCall.stop. rewrite Nat.eqb_refl,orb_true_r. apply SelectRun.leaf.
      apply Next. exists b,cap,K',ro',arr. exact (conj Lookup (conj Intact (conj Origin (conj Free
        (conj X (conj Y (conj Grow (conj After Home)))))))).
Qed.
End LocalGetterRow.

Section GetCall.
(** A [[getter]] borrows space below the private frame. The caller
    must show that the loan protects its saved registers and stack
    words, then recover the frame from the getter's return contract. *)
Import List Bool String ZArith Lia Relations.
Import Term Syntax Maps Values Memory Semantics.
Import SelectFootprint Asm Plan Layout Regs EmitData Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64GetterLayout Amd64GetterCache Amd64GetterCold
  Amd64Checks Amd64NativeHeap Amd64File Amd64AuditDecode Amd64LoopGuard Amd64AuditTransfer
  Amd64AuditRegisters Amd64Labels Amd64AuditCompiler Amd64Compiled Amd64StaticUsesLines Located LocatedAllocation
  Gimso SelectTerms SelectRep SelectRuntime SelectRetained SelectFile SelectFragment SelectReturn SelectCall
  SelectDriver SelectStack SelectGetter SelectHelper SelectCold SelectGetterCall SelectGetterFrame
  SelectInv SelectCopy SelectRuntimePoll SelectCollect SelectPoll SelectFunctionGet SelectGetterForm SelectMap SelectMapHelper SelectMoves.
Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Import SelectGetterRoots SelectMapKeep.
Theorem converted_roots {ys : list Values.word} {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt os} (a : addresses rt (output_lines os)) c inner ge (mode : routing a) rep pc u w md K ro arrays n (remote : bool) s f st locals cs b ins j m fuel pl rc :
  let outer := call_machine c in let sy := Abi.module_symbols md in let pm := function_placement sy f in
  let l := at_inst f st locals cs b ins j m fuel in
  let run := run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge (layout_of md) (cuts os md) rep c in
  validated md -> plain_module md -> no_dropped_reads md -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true -> environment_of md rt ge -> honest w rt -> BufferedAccess.setup w md c inner ->
  returns_outside a c /\ BufferedBase.support w md os a mode c ->
  ConvertedCut.anchor w md os a c ys inner u -> getter_core OutsideStep result w md os a ge mode c n remote ->
  In (IFunc f) md -> Abi.lower_function sy f = Some pl ->
  allocated_context sy f pl = Some rc -> SelectPollFrame.check pm rc = true ->
  active_frame w md os a inner s l u -> FixedSender.backed c u -> retained_on w md c l u K ro arrays ->
  demands w md K m ro u (lc_frame l) (get_reg S64 RBP u) [] -> suspended_demands w md c l u K ro ->
  mapped_slots w outer K m u -> lock_state w (bytes u) (tls outer) = released -> tls u = tls s ->
  symbol_address rt (origin_label (name_text (fn_name f)) "c") = Some (reg64_at u RSI) ->
  reaches mode c pc u -> nth_error (output_lines os) pc = Some (ins0 "call" [get_operand remote n]) ->
  (S pc < List.length (output_lines os))%nat ->
  (forall t x cap K' ro' arr, let next := at_inst f (after_poll st t) locals cs b ins j m fuel in
    lookup n (ge_globals ge) = Some (mkPtr x cap) ->
    ConvertedCut.anchor w md os a c ys inner t ->
    get_reg S64 RAX t = x -> get_reg S64 RDX t = x -> FixedSender.backed c t -> active_frame w md os a inner s next t ->
    retained_on w md c l t K' ro' arr -> demands w md K' m ro' t (lc_frame l) (get_reg S64 RBP t) [] ->
    suspended_demands w md c l t K' ro' -> mapped_slots w outer K' m t -> lock_state w (bytes t) (tls outer) = released ->
    home_lower w K' m ro' t x cap ->
    (forall h obj, K' h -> object_region h (m_regions m) = Some obj -> r_kind obj = Stack -> K h) ->
    (SelectLocalState.live w md c l u -> local_roots w md c l u K ro -> SelectLocalHomes.local_homes w md c l u K' ro') ->
    (forall d, slot_ok rc s u d -> contents s t d = contents s u d) ->
    run (cuts os md (S pc)) l (S pc) t) -> run false l pc u.
Proof.
  intros outer sy pm l run Valid Plain Reads Built Unique Env H Setup Out Anchor Core Fn Plan Ctx Check State Map Heap Live Wait Scanned Free TLS Symbol Reach Line Size Done.
  pose proof (BufferedAccess.public _ _ _ _ Setup) as Ready.
  pose proof (BufferedAccess.preserve _ _ _ Ready) as Preserve.
  pose proof (proj1 (BufferedAccess.private_root _ _ _ _ Setup)) as Below.
  destruct (BufferedAccess.private_root _ _ _ _ Setup) as (_ & _ & T & Lim & Top & _).
  destruct (BufferedAccess.limits _ _ _ Ready) as (Floor & Apart & _).
  fold outer in Below,T,Lim,Top,Apart,Floor. unfold stack_slack in Floor,Apart.
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Parents).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & Thread).
  destruct (here _ _ _ _ _ _ _ _ State) as (pl' & rc' & P & C & Body).
  change (Abi.lower_function sy f = Some pl') in P. change (allocated_context sy f pl' = Some rc') in C.
  rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
  destruct (scan_getter w md os a c inner s l u K ro arrays pl rc Valid Plain Reads H Setup Fn Plan Ctx Check State Map Heap Scanned Live Wait Free TLS Symbol)
    as (Passed & Range & Align & Protect & NZ & End & Kept & Now & Older & Entry & Small & Trace).
  pose proof (proj1 (proj2 (proj2 Entry))) as Low.
  assert (Framed : rc_framed rc = true) by (unfold SelectPollFrame.check in Check; rewrite !andb_true_iff in Check; tauto).
  pose proof (body_frame _ _ _ _ _ Body) as Frame.
  assert (LimitNow : limit u = limit outer).
  { unfold limit at 1. rewrite TLS. exact (eq_trans (current_limit _ _ _ _ _ _ _ _ State) (eq_trans Limit Lim)). }
  refine (Core rep l pc u _ ro arrays Valid Built Unique Env H Ready Out Reach Line Size _ Kept Entry _ _).
  - unfold FunctionImage.room. cbv zeta. fold outer in Range |- *. split; [lia|]. split; [exact Align|]. split; [exact LimitNow|]. split; [lia|]. split; [lia|].
    intros off I. assert (8 <= off <= 32) by (destruct I as [<-|[<-|[<-|[<-|[]]]]]; lia).
    apply (BufferedScan.stack_word_access w md c u _ Ready Map); fold outer; unfold stack_slack; lia.
  - intros t Reg Mapped Bytes. fold outer in Bytes.
    assert (Words : forall x, stack u <= x -> same_word u t x).
    { intros x Lo. split; [|unfold accessible; now rewrite Mapped]. apply read_at_agree. intros i I. cbn in I. apply Bytes; lia. }
    assert (Rows : rows_kept w u t).
    { intros origin Bounds p o Link. pose proof (proj1 (Bounds p o Link)).
      split; [apply Words; lia|]. split; [intro; apply Words; lia|]. intros _ i I. unfold ordinary in I. apply Words; lia. }
    constructor; [exact Reg| | | |intros; now rewrite Mapped| | |exact Rows|].
    + change (top_link outer t = top_link u u). unfold top_link. rewrite TLS,Thread,T. apply read_at_agree. intros i I. cbn in I.
      unfold thread_top_frame. apply Bytes; unfold stack_slack; lia.
    + change (word_at t (tls outer) = word_at u (tls outer)). apply read_at_agree. intros i I. cbn in I. apply Bytes; unfold stack_slack; lia.
    + intros origin Bounds p o Link. destruct (Rows origin Bounds p o Link) as [Next [Origin _]].
      split; [exact (proj1 Next)|intro Ne; exact (proj1 (Origin Ne))].
    + intros x _ _ Above Away. apply Bytes; lia.
    + eapply private_metadata_by; [exact Preserve|]. intros x Away. split; [apply Bytes; fold outer in Away; lia|now rewrite Mapped].
    + intros origin Bounds p o Link Hi Lo i Cell Match q Q.
      pose proof (SelectAuxGetter.cell_floor _ _ _ _ _ _ _ Hi Cell Q). apply Words; lia.
  - intros t (x & cap & K' & ro' & arr & Lookup & Keep & Origin & Lock & Addr & Lower & Grow & New & Root).
    assert (Next : retained_on w md c l t K' ro' arr) by (destruct New as [? ? ? ? ? ? ? ? Held ?]; destruct Held; constructor; try assumption; constructor; assumption).
    assert (Private : suspended_demands w md inner l u (scanned w K u (passed u) m) ro).
    { unfold suspended_demands in Older |- *. cbv zeta in Older |- *. unfold top_link in Top |- *. now rewrite T,Top. }
    pose proof (waiting_at _ _ _ _ _ _ _ _ _ Chain (here _ _ _ _ _ _ _ _ State) Parents Private) as All.
    destruct (getter_returned (ys:=ys) w md os rt a c inner s f st locals cs b ins j m fuel u t pl rc ls _ ro K' ro' st arrays Valid Setup (linked_origins _ _ H) Fn Anchor Kept Small State Map Chain Parents
      Plan Ctx Framed Body Protect NZ Low End (proj1 Range) Keep ltac:(destruct Origin as [Same|Changed]; [now left|right; now rewrite Changed,Passed]) Grow Now All) as (Held & Back & After & Suspended & Active & Slots).
    apply (Done t x cap K' ro' arr); try assumption.
    + intros h obj NewRoot Found Kind. exact (proj1 (proj2 (proj2 (proj2 Grow)) h obj NewRoot Found Kind)).
    + intros Alive Local p r P C F y k d o e Y E T' X i I.
      pose proof (proj2 (Trace ltac:(discriminate) Alive Local) p r P C F y k d o e Y E T' X i I) as Old.
      eapply home_change; [exact Old|reflexivity|exact (proj1 Grow)|exact (proj1 (proj2 Grow))|exact (proj1 (proj2 (proj2 Grow)))|intros; now split].
    + intros d Good.
      pose proof (convention_after w (PacketTransfer.physical c) s u t Keep (eq_trans TLS (eq_trans Thread T)) (proj1 Frame) (proj1 Range) ltac:(change (stack s <= stack outer); lia) ltac:(cbn [PacketTransfer.physical call_machine]; fold outer in Range |- *; lia)) as Conv.
      refine (proj1 (stack_kept _ _ _ _ (proj1 Conv) (at_slot s d) _)).
      unfold stack_word. rewrite (proj1 (previous _ _ _ Frame Framed TLS)).
      change (reg64_at u RSP) with (stack u). change (reg64_at u RBP) with (get_reg S64 RBP u).
      rewrite (proj1 Frame),(proj1 (proj2 Frame)). pose proof (slot_origin _ _ _ _ Good Framed).
      pose proof (slot_range _ _ _ _ Good). unfold at_slot in *. lia.
Qed.
End GetCall.
Import List String ZArith Bool Relations Lia.
Import Term Maps Syntax Values Memory Semantics Dominance.
Import Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64File Amd64Checks Amd64AllocatedHome Located LocatedAllocation LocatedTyped
  SelectRep SelectFile Gimso EmitInst SelectRetained SelectScalar SelectFragment Emit
  Amd64Compiled Amd64StaticUsesLines Amd64Labels Amd64EmitListing SelectLayout SelectDriver
  Amd64AuditCompiler Amd64AuditEffect Amd64Survives SelectMoves SelectLoadForm SelectRoutes
  SelectWindows SelectLoad SelectLet SelectCompare SelectInv LocatedNeed SelectTyped SelectTerms
  SelectGetterForm SelectGetterSetup SelectGetterRoots SelectGetterResult SelectLiveness SelectRuntimePoll SelectPointerFrame SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Import SelectGetterRun.

Definition cached w rt md n := match SelectRuntime.data_cache w n with
  | Some (g,flag) => SelectCold.getter_ok md n && DirectProvider.cache_ok w n g flag &&
    DirectProvider.located_at (symbol_address rt (".LpizlonatedGP_" ++ name_text n)%string) (SelectRuntime.address g) &&
    DirectProvider.located_at (symbol_address rt (data_object_symbol (name_text n))) (SelectRuntime.payload_base g - 16) &&
    existsb (fun it => match it with
      | IData k lk _ _ => name_eqb n k && match EmitData.linkage_flags lk with
        | Some (_,fs) => Bool.eqb flag (EmitData.has_readonly fs) | _ => false end
      | _ => false end) md
  | None => false end.

Definition accepts w rt os md x := DirectGetter.accepts (fun _ => false) os md x &&
  match action x with
  | Instruction _ _ _ (EPlain _ (PAbi [AOrigin; AGetter (GetLocal n) _])) => cached w rt md n
  | _ => false end.

Section File.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv).
Let lo := layout_of md.
Theorem row (mode : routing a) c ys call before flags words ctx :
  SelectRuntime.honest w rt -> environment_of md rt ge -> program_ok md ge ->
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  MissEntry.entry w md c before flags call ys words ctx ->
  returns_outside a c /\ BufferedBase.support w md os a mode c ->
  (forall n dst t, ImageGet.visible (output_lines os) = true ->
    label_pc (output_lines os) (getter_symbol (name_text n)) = Some dst ->
    (dst < List.length (output_lines os))%nat -> stays mode (ins0 "call" [get_operand false n]) t) ->
  forall x l pc u, site os md x l pc -> reaches mode c pc u -> cuts os md pc = true ->
  ConvertedInvoke.nested OutsideStep w md os a ge c ys c l pc u -> accepts w rt os md x = true ->
  run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned (ConvertedDelivery.returned OutsideStep w ge call)
    ge lo (cuts os md) (ConvertedChild.combined OutsideStep w md os a mode ge c ys call) c false l pc u.
Proof.
  intros Honest Environment Program Built Labels Entry Outside Route x l pc u Site Machine Cut Child Test0.
  pose proof Program as (Valid & Plain & Reads & Env).
  destruct Child as (_ & NE & Actual & Replay & Account & Bank & Map & Roots & Locals & _ & inner & Anchor & Phase & Direct).
  destruct (ConvertedChild.setup w md os a c ys call _ _ _ _ _ _ Entry Anchor) as [Setup _].
  pose proof (BufferedAccess.public _ _ _ _ Setup) as Ready.
  unfold accepts,DirectGetter.accepts in Test0. rewrite !andb_true_iff in Test0.
  destruct Test0 as [[[Ok Visible] _] Cache].
  destruct (getter_shape _ _ Ok) as (ord & eb & off & idx & n & d & remote & Act & Test & Dest & Source).
  rewrite Act in Cache. destruct remote; [discriminate|].
  change (cached w rt md n = true) in Cache.
  assert (Obj : SelectWeak.object_value w md ge n).
  { left. unfold cached in Cache. destruct (SelectRuntime.data_cache w n) as [[g flag]|]; [|discriminate].
    rewrite !andb_true_iff in Cache. tauto. }
  apply andb_true_iff in Dest as [Dest Check]. unfold SelectAllocForm.result_ok in Dest. cbn zeta in Dest.
  destruct (slot _ _) as [dest|] eqn:Slot; [|discriminate]. rewrite !andb_true_iff,negb_true_iff in Dest.
  destruct Dest as [[[Wide Member] Kept] AddrOk]. apply temp_member in Member.
  destruct (getter_window os md x _ _ _ _ _ _ _ false Valid Built Labels Act Test AddrOk Wide Slot Check) as (Lines & Len & Empty).
  destruct Site as (X & Fn & Listing & Match). unfold matches in Match. rewrite Act in Match.
  assert (Here : pc = start os x /\ instruction_at x ord eb off (EPlain idx (PAbi [AOrigin; AGetter (get_kind false n) d])) (lf_at (lc_frame l))).
  { destruct (lf_at _) as [|name [pred|]|]; try contradiction. destruct Match as [Here|[R _]]; [exact Here|].
    rewrite Empty in R. contradiction. }
  clear Match. destruct Here as [Start Site].
  destruct Phase as [child fr st cs fuel pc u Frame Load Seed Incoming Before|l pc u Control [entry Active] _|l pc u r' z Resume _ _|].
  4: { destruct Site as (b & pre & g & post & _ & _ & _ & _ & _ & Point & _). discriminate. }
  - destruct Site as (b & pre & g & post & _ & _ & _ & _ & _ & Point & _).
    unfold call_frame in Frame. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks (call_function child)); [discriminate|].
    injection Frame as <-. cbn [lc_frame placed lf_at fr_at] in Point. destruct (variadic_func _); discriminate.
  - subst pc. destruct l as [[f st locals doom pt] cs m fuel]. destruct Control as (Doom & Objects & Neg & _).
    cbn [lc_frame lc_callers lf_fn lf_at lf_locals lf_doomed] in Fn,Doom,Objects,Site. subst f doom.
    pose proof (instruction_position os _ _ _ _ _ _ Act Site) as Pos.
    pose proof (position_lines _ _ _ _ _ Listing _ _ _ Pos) as Placed.
    destruct Site as (b & pre & g & post & B & E & Aligned & Prefix & Pick & Point & _).
    destruct (copy_source _ _ _ _ _ _ _ _ _ _ _ Aligned Prefix Pick (Source _ B)) as (lead & trail & Code & Lead & Trail).
    assert (Next : aligned (lowered x) b eb ((pre ++ [g]) ++ post)) by (now rewrite <- app_assoc).
    destruct (suffix_site os md x X Listing ord b eb (pre ++ [g]) post B E Next)
      as ([Cut' Begin] & extra & rest & Tail & Extra & Site').
    rewrite <- app_assoc in Tail. cbn [app] in Tail. rewrite Code,Tail,<- app_assoc in Point.
    set (ins := lead ++ Let d P Copy [Global n] :: (trail ++ extra) ++ rest).
    assert (Pt : pt = Exec (b_label b) ins (b_jump b)) by (rewrite Point; unfold ins; now rewrite <- app_assoc).
    clear Point. subst pt.
    assert (End : S (S (S (S (S (S (start os x)))))) =
      (S (List.length (before_block os (index x) (fn x) (lowered x) (context x) ord)) +
       List.length (flat_map (reinst_lines (context x) (eb_label eb)) (flat_map chosen (pre ++ [g]))))%nat).
    { unfold start. unfold emitted in Len. rewrite Act in Len |- *. rewrite flat_map_app,Prefix,flat_map_app,length_app.
      cbn [flat_map]. rewrite Pick,app_nil_r. cbn [flat_map]. rewrite app_nil_r. lia. }
    assert (Interior : forall j, (start os x < j < start os x + 6)%nat -> cuts os md j = false).
    { intros j Range. apply (window_interior os md x (start os x) j Built X (Nat.le_refl _)).
      unfold window. rewrite Empty,Nat.sub_diag. cbn [skipn find]. now rewrite Len. }
    destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At.
    pose proof (valid_function_temps _ _ Valid At) as Unique.
    set (pm := lo_place lo (fn x)).
    assert (Pm : pm = allocated_placement (fn x) (lowered x) (context x)).
    { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
    assert (Inventory : pm_temps pm = function_temps (fn x)) by now rewrite Pm.
    assert (LD : pm_lower pm d = HSlot dest).
    { rewrite Pm. cbn [allocated_placement pm_lower]. unfold lower_home. unfold kept in Kept. now rewrite Kept,Slot. }
    rewrite <- Pm in Check. rewrite <- Inventory in Member.
    assert (Kind : forall k, In (d,k) (pm_temps pm) -> k = P).
    { rewrite Inventory in Member |- *. intros k I. exact (LocatedCuts.unique_class _ _ _ _ Unique I Member). }
    assert (Last : prepared_insts (trail ++ extra) = []) by (unfold prepared_insts in *; now rewrite flat_map_app,Trail,Extra).
    destruct Roots as (K & ro & arrays & Heap & Exclude & [Live _] & Wait & Scanned & Free).
    destruct (SelectFamilies.origin_address md os a Built x "c" X (or_introl eq_refl)) as (loc & Symbol & Size).
    rewrite Lines in Placed.
    set (curr := cursor (fn x) st locals cs (b_label b) ins (b_jump b) m fuel).
    set (rel := ConvertedChild.combined OutsideStep w md os a mode ge c ys call).
    refine (converted_setup a ge mode rel c inner (start os x) u w md K ro arrays entry curr (lowered x) (context x) loc
      (get_operand false n) d Setup Plan Ctx Check Active Map Live Wait Heap
      Symbol Size Machine Placed (Interior (S (start os x)) ltac:(lia)) (Interior (S (S (start os x))) ltac:(lia)) _).
    intros Prepared Back Current Parents Before TLS Addr Reach Here.
    destruct (placed_cons _ _ _ _ Here) as [Call TailLines].
    assert (Room : (S (S (S (start os x))) < List.length (output_lines os))%nat).
    { apply nth_error_Some. rewrite (proj1 (placed_cons _ _ _ _ TailLines)). discriminate. }
    refine (converted_roots (ys:=ys) a c inner ge mode rel (S (S (start os x)))
      (set_reg S64 RSI loc (set_reg S64 RDI (tls (call_machine c)) u)) w md K ro arrays n false entry (fn x) st locals cs (b_label b) ins (b_jump b) m fuel (lowered x) (context x)
      Valid Plain Reads Built Labels Environment Honest Setup Outside ltac:(eapply ConvertedChild.keep; [exact Anchor|intros; reflexivity])
      (local_getter _ _ _ _ _ _ _ _ _ _ n Obj (fun dst t => Route n dst t Visible)) At Plan Ctx Check Prepared Back Before Current Parents
      ltac:(eapply SelectMapLocal.same_words; [| |exact Scanned]; reflexivity) Free TLS Addr Reach Call Room _).
    intros t base cap more ro' arr after Lookup Held AX DX Mapped Frame Retained Live' Wait' Slots Lock Root OldStack Trace KeepWords. rewrite Interior by lia.
    destruct (here _ _ _ _ _ _ _ _ Frame) as (pl & rc & Plan' & Ctx' & Body).
    cbn [after SelectCopy.at_inst lc_frame lf_fn lf_store] in Plan',Ctx',Body. rewrite Plan in Plan'. injection Plan' as <-.
    rewrite Ctx in Ctx'. injection Ctx' as <-.
    assert (Good : slot_ok (context x) entry t dest).
    { eapply (slots _ _ _ _ _ _ _ _ Frame _ _ d P dest Plan Ctx); cbn [after SelectCopy.at_inst lc_frame lf_fn];
      rewrite <- Pm; [exact Member|now right]. }
    assert (Home : output_home pm (context x) entry t d /\ pm_home pm d <> HSlot dest).
    { apply (SelectAllocForm.address_home _ x _ _ _ _ _ Ctx Pm Kept AddrOk). intros e Place.
      eapply (slots _ _ _ _ _ _ _ _ Frame _ _ d P e Plan Ctx); cbn [after SelectCopy.at_inst lc_frame lf_fn];
        rewrite <- Pm; [exact Member|now left]. }
    destruct Home as [Out Sep].
    pose proof (BufferedAccess.private_root _ _ _ _ Setup) as (Below & _ & Thread & Limit & Top & _).
    destruct (bounds_at _ _ _ _ _ _ _ _ Frame) as [High0 Lim0].
    assert (Bounds : within (PacketTransfer.physical c) entry) by
      (change (stack entry <= stack (call_machine c) /\ limit entry = limit (call_machine c)); lia).
    pose proof (BufferedAccess.preserve _ _ _ Ready) as Preserve.
    destruct (BufferedAccess.limits _ _ _ Ready) as (_ & Apart & _).
    destruct (suspended_at _ _ _ _ _ _ _ _ Frame) as (ls & Chain & Previous).
    destruct (SelectStack.chain_bounds _ _ _ _ _ _ Chain) as (High & Lim & ThreadEq).
    refine (ProviderLoan.transfer a mode OutsideStep (ConvertedDelivery.returned OutsideStep w ge call) ge lo c (cuts os md) rel (cuts os md) (fun _ H => H) false _ _ _ _).
    refine (helper_moves_by md a (ProviderLoan.restricted a mode) ge (cuts os md) _ (PacketTransfer.physical c) entry (fn x) (lowered x) (context x) st locals cs (b_label b) curr (trail ++ extra) rest (b_jump b)
      m fuel t d Copy [Global n] dest (S (S (S (start os x)))) base base _ Plan Ctx Out Wide Slot Member Kind Sep LD
      Bounds Good Body (local_locations _ _ _ _ _ _ _ _ lead _ _ _ _ Lead) Last ltac:(discriminate) _ AX DX TailLines _ _ _); [|apply Interior; lia|apply Interior; lia|].
    { intros fr _. cbn [inst_step op_arg_classes map2_option value_x]. now rewrite Lookup. }
    intros out v next Local State M Private Update Words.
    destruct (RemoteSnapshot.pointers _ _ _ _ _ _ _ _ _ _ _ Program Entry Replay) as [History Inputs].
    destruct (carry_path_body _ _ _ _ _ Valid Plain Reads Env History Local) as (_ & _ & Earlier).
    assert (Prior : forall y e, In (y,P) (function_temps (fn x)) -> needed (fn x) (Exec (b_label b) rest (b_jump b)) y ->
      pm_lower pm y = HSlot e -> e <> dest -> needed (fn x) (Exec (b_label b) ins (b_jump b)) y /\ exists p, read_temp pm st y P = Some (WPtr p)).
    { intros y e Class Need SlotY Ne. assert (Other : ~ In y [d]) by (intros [->|[]]; congruence).
      pose proof (proj1 (Earlier y Need Class Other e SlotY)) as LiveY.
      split; [exact LiveY|exact (Inputs y Class LiveY)]. }
    destruct (pair_frame_by w md os a c inner entry (fn x) st (after_poll st t) out locals cs (b_label b) ins rest (b_jump b) m fuel
      t v more more ro' arr dest base _ _ _ Valid At (SelectRuntime.linked_origins _ _ Honest) Slots Preserve (Z.lt_le_incl _ _ Below) Thread Top Bounds ltac:(lia) Frame Plan Ctx Live' Wait' Lock State M Private (fun _ H => H) (fun _ _ H => H) (fun _ _ _ _ H => H)
      Retained Root Update (or_intror (conj (RootPointerHomes.prior_headers _ _ _ _ _ _ _ _ _ _ _ _ _ Active Locals
        ltac:(discriminate) Plan Ctx ltac:(intros e Safe _ _; apply KeepWords; destruct Safe; constructor; assumption)) Words)) Prior) as [Frame' Resident].
    rewrite End,Cut'. apply as_tree,SelectRun.leaf. unfold ProviderLoan.next. rewrite Cut'. apply as_tree,SelectRun.leaf.
    right. left. split; [now apply Site'|]. split; [reflexivity|]. split; [exact NE|].
    split; [exact (RemoteReplay.local _ _ _ _ _ _ _ _ Program (proj1 (proj1 Entry)) Actual Local)|].
    split; [exact (RemoteReplay.local _ _ _ _ _ _ _ _ Program (proj1 (proj1 Entry)) Replay Local)|].
    split; [exact Account|]. split; [exact Bank|]. split; [|split; [|split]].
    + unfold FixedSender.backed. now rewrite M.
    + destruct Resident as (Heap' & Active' & Parents'). exists more,ro',arr. split; [exact Heap'|].
      split.
      { split.
        - refine (SelectLocalHeapWrite.exclude_stack _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Locals Plan Ctx (proj1 Exclude) _).
          intros h obj Found _ KindOf New. exact (OldStack h obj New Found KindOf).
        - eapply RootPointerHomes.result_homes with (K:=more) (ro:=ro');
            [exact Active|exact (here _ _ _ _ _ _ _ _ Frame')|exact Plan|exact Ctx| |reflexivity|reflexivity|reflexivity|
             |exact Words|].
          + eapply SelectAuxCut.registers; [| | |apply Trace; [exact Locals|split; [exact (proj1 Exclude)|]]]; try reflexivity.
            eapply SelectAuxCut.registers; [| | |exact (proj2 Exclude)]; reflexivity.
          + intros e Safe _ _. apply KeepWords. destruct Safe. constructor; assumption.
          + intros lw k Old. eapply home_change; [exact Old|reflexivity|auto|auto|auto|].
            intros q Q. destruct (metadata_at _ _ _ _ _ _ _ _ Heap q Q), (metadata_at _ _ _ _ _ _ _ _ Heap' q Q). split; congruence. }
      split; [|exact Parents'].
      apply at_cut; [|exact Active']. destruct (proj2 (ConvertedLive.typed _ _ _ _ _ _ _ _ _ _ _ Program Entry Replay)) as [D R].
      exact (SelectForwardKeep.past_helper (fn x) D (b_label b) lead (Let d P Copy [Global n]) (trail ++ extra) rest (b_jump b) R ltac:(discriminate) Last).
    + eapply SelectLocalState.carry; [exact Locals|reflexivity|reflexivity|reflexivity|discriminate|discriminate| |auto|exact (SelectLocalState.active_base _ _ _ _ (here _ _ _ _ _ _ _ _ Active))|exact (SelectLocalState.active_base _ _ _ _ (here _ _ _ _ _ _ _ _ Frame'))|].
      * symmetry. unfold ins. cbn [SelectLocalState.remaining next cursor lc_frame lf_at].
        rewrite (skip_declarations _ _ Lead). exact (skip_declarations _ _ Last).
      * intros pl rc f Lower Context y k Layout. unfold f in Lower,Context,Layout. cbn [lc_frame lf_fn] in Lower,Context,Layout.
        rewrite Plan in Lower. injection Lower as <-. rewrite Ctx in Context. injection Context as <-.
        eapply SelectLocalKeep.kept_binding; [exact Layout|exact (area _ _ _ _ _ _ _ _ Active _ _ Plan Ctx)|].
        intros e Safe Away _. rewrite (Words e (slot_align _ _ _ _ Safe) ltac:(cbn [lf_fn] in Away; rewrite <- Pm in Away; exact Away)).
        apply KeepWords. destruct Safe. constructor; assumption.
    + split; [exact Begin|]. exists inner. split.
      * eapply ConvertedChild.keep; [exact Held|]. intros p Range. apply Private. right. left. lia.
      * split.
        -- apply running; [|now exists entry|exact Begin]. split; [reflexivity|]. split; [exact Objects|]. split; [exact Neg|discriminate].
        -- unfold ConvertedInvoke.direct in *. rewrite (ConvertedScalar.level md _ _ _ State ltac:(discriminate)).
           rewrite (ConvertedScalar.level md _ _ _ (here _ _ _ _ _ _ _ _ Active) ltac:(discriminate)) in Direct. exact Direct.
  - subst pc. destruct Resume as (y & Y & R & Bound). pose proof (resume_bound os md _ _ R).
    destruct (file_apart os md x y Built X Y) as [->|[A|A]]; unfold finish in *; lia.
Qed.
End File.
