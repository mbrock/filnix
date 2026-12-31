(** To read the next argument, the processor needs to know where the
    caller stored the value and its [[aux]] slot. The helper returns
    both addresses without running the collector. *)
From Backend Require BufferedAfter BufferedCursorHeap.
From Backend Require BufferedBase BufferedHelper BufferedOrigin BufferedScan FixedSender.

From Stdlib Require Import List Bool String ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics.
From Backend Require Import SelectFootprint Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditCompiler Amd64StaticUsesLines Amd64Checks
  Located LocatedAllocation Gimso SelectTerms SelectRep SelectStack SelectInv SelectDriver SelectReturn
  SelectRuntime SelectRetained SelectRuntimePoll SelectPoll SelectGetter SelectHelper SelectCold SelectCopy
  SelectGetterFrame SelectFile SelectCollect SelectMap SelectMapHelper SelectScalar SelectCursorHeap SelectLiveness.
From Backend Require SelectCursorRead SelectCursorStep SelectPollFrame.
From Backend Require Import SelectRouting.
From Backend Require RootSaved RootAfter RootKind RootScan PacketRoot PacketTransfer ColdOrigin ProviderRoot RootHelper BufferEntry RootCursorHeap.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Theorem cursor_call_by {how : BufferedOrigin.binding} {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt os} (a : addresses rt (output_lines os)) c inner ge (mode : routing a) rep pc v
    w md K ro arrays s f st locals cs b lead rest j m fuel pl rc d k q p n :
  let outer := call_machine c in let sy := Abi.module_symbols md in let pm := function_placement sy f in
  let u := thread_view outer v in let ins := Let d k VaArg [Tmp q] :: rest in
  let l := at_inst f st locals cs b (lead ++ ins) j m fuel in let cur := at_inst f st locals cs b ins j m fuel in
  let addr := align_up (load_bytes m (ptr_addr p) 8) 8 in
  let run := run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge (layout_of md) (cuts os md) rep c in
  validated md -> compiles_to_amd64 md (output_lines os) -> honest w rt ->
  BufferedBase.setup w md c inner -> BufferedBase.anchor w md os a how c inner u -> returns_outside a c /\ BufferedBase.support w md os a mode c ->
  In (IFunc f) md -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  SelectPollFrame.check pm rc = true -> active_frame w md os a inner s l u -> FixedSender.backed c u -> retained_on w md c l u K ro arrays ->
  demands w md K m ro u (lc_frame l) (get_reg S64 RBP u) [] -> suspended_demands w md c l u K ro ->
  mapped_slots w outer K m u -> prepared_insts lead = [] ->
  lookup q (view pm st) = Some (WPtr p) -> (k = W \/ (k = L \/ k = Double) \/ k = P) -> va_cell k = Some (n,8) ->
  cursor_input w K m ro arrays v p k ->
  reaches mode c pc v -> nth_error (output_lines os) pc = Some (ins0 "call" [plt helper]) ->
  (forall t base x next, let after := at_inst f (after_poll st t) locals cs b (lead ++ ins) j next fuel in
    aux_at m (ptr_addr p) = object_cap base (ro base) -> K base ->
    reg64_at t RAX = addr -> reg64_at t RDX = (if arrays base =? 0 then 0 else arrays base + (addr-Values.addr base)) ->
    va_arg_res k p m = Some (RVal x,next) -> m_regions next = m_regions m ->
    BufferedBase.anchor w md os a how c inner t -> FixedSender.backed c t -> active_frame w md os a inner s after t -> retained_on w md c after t K ro arrays ->
    demands w md K next ro t (lc_frame l) (get_reg S64 RBP t) [] -> suspended_demands w md c after t K ro ->
    mapped_slots w outer K next t -> lock_state w (bytes t) (tls outer) = lock_state w (bytes u) (tls outer) ->
    run (cuts os md (S pc)) cur (S pc) t) -> run false l pc v.
Proof.
  intros outer sy pm u ins l cur addr run Valid Built H Setup Anchor Out Fn Plan Ctx Check State Map Heap Live Wait Scanned Lead Word Kind Size Input Reach Line Done.
  pose proof (BufferedBase.public _ _ _ _ Setup) as Ready.
  pose proof (BufferedBase.preserve _ _ _ Ready) as Preserve.
  pose proof (proj1 (BufferedBase.private_root _ _ _ _ Setup)) as Below.
  destruct (BufferedBase.private_root _ _ _ _ Setup) as (_ & _ & T & Lim & Top & _).
  destruct (BufferedBase.limits _ _ _ Ready) as (_ & Apart & _).
  fold outer in Below,T,Lim,Top,Apart.
  assert (Swap : forall z t, suspended_demands w md c z t K ro <-> suspended_demands w md inner z t K ro).
  { intros. unfold suspended_demands. cbn zeta. unfold top_link in Top |- *. now rewrite T,Top. }
  apply Swap in Wait.
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Parents).
  pose proof (waiting_at _ _ _ _ _ _ _ _ _ Chain (here _ _ _ _ _ _ _ _ State) Parents Wait) as All.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & Thread).
  assert (TLS : tls u = tls s).
  { rewrite Thread,T. unfold u,thread_view,tls. rewrite get_set_reg_same by easy. apply wrap_small,get_reg_range. }
  pose proof (retained_change_by _ _ _ _ _ v _ _ _ Preserve Heap eq_refl ltac:(intros; now split)) as Actual.
  destruct (here _ _ _ _ _ _ _ _ State) as (pl' & rc' & P0 & C & Body).
  change (Abi.lower_function sy f = Some pl') in P0. change (allocated_context sy f pl' = Some rc') in C.
  rewrite Plan in P0. injection P0 as <-. rewrite Ctx in C. injection C as <-.
  pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
  destruct (SelectPollFrame.slow_frame_by outer pm rc s st u Apart
    (fun p => BufferedScan.stack_word _ _ _ outer p Ready ltac:(intros x X; reflexivity)) Check Area Body ltac:(lia) ltac:(lia) ltac:(lia)
    (entry_aligned _ _ _ _ _ _ _ _ State) TLS) as (Range & Align & Protect & NZ & _ & _ & End & Sep & _).
  assert (Framed : rc_framed rc = true) by (unfold SelectPollFrame.check in Check; rewrite !andb_true_iff in Check; tauto).
  pose proof (body_frame _ _ _ _ _ Body) as Frame.
  assert (Low : stack u <= top u).
  { rewrite (proj1 (previous _ _ _ Frame Framed TLS)), (proj1 (proj2 Frame)).
    pose proof (proj1 (exit_link _ _ _ Area Framed)). unfold frame_link,at_slot. lia. }
  assert (Skip : lreachable ge (layout_of md) l cur).
  { exact (local_run _ _ _ _ _ (local_locations ge (layout_of md) [] f st locals cs b lead ins j m fuel Lead)). }
  eapply (BufferedHelper.line w md a mode ge _ _ rep c l pc v helper); [exact Ready|exact H|exact Built|exact Out|exact Reach|exact Line|
    |discriminate| | |exact (proj1 Input)|exact (locks_at _ _ _ _ _ _ _ _ Actual)|intros Bad; discriminate| |].
  - reflexivity.
  - unfold helper,reporter; simpl; intuition discriminate.
  - split; [change (limit outer <= stack u <= stack outer); lia|].
    split; [exact Align|]. split; [right; right; now left|]. right. right. unfold helper,site_helpers. simpl. tauto.
  - intros why Stop. destruct (SelectCursorStep.reported md ge f st locals cs b d q k rest j m fuel p Word
      w K ro arrays v why Input Stop) as (reason & Final & Match).
    right. exists cur,reason. exact (conj Skip (conj Final Match)).
  - intros t ValidCall Loan Call Storage At. exists cur. split; [exact Skip|].
    assert (Prefix : helper_prefix c v).
    { pose proof (active_prefix inner _ _ _ _ _ _ Chain Frame Framed (eq_trans TLS Thread) ltac:(lia) NZ ltac:(lia)) as Pre.
      unfold helper_prefix in Pre |- *. cbv zeta in Pre |- *. fold outer.
      assert (Saved : top (call_machine inner) = top outer).
      { change (top_link (call_machine inner) (call_machine inner) = top_link outer outer). unfold top_link. now rewrite T. }
      unfold top_link in Pre |- *. rewrite T,Saved in Pre. destruct Pre as (_ & Ne & Bound & links & Prefix).
      split; [change (stack u <= stack outer); lia|]. split; [exact Ne|]. split; [change (top_link outer u < stack outer + 8); unfold top_link; lia|]. exists links.
      enough (forall xs h, linked_prefix u (top outer) h xs -> linked_prefix v (top outer) h xs) by now apply H0.
      induction xs; cbn [linked_prefix]; intuition. }
    destruct (cursor_ok _ _ H v t ValidCall Call) as [Conv Effect].
    destruct (Effect _ _ _ _ _ _ Input) as [Head Result].
    pose proof Input as (_ & _ & _ & _ & _ & Cell). rewrite Size in Cell. injection Cell as Width Al.
    cbn zeta in Result. rewrite <- Al in Result.
    destruct Result as (base & Cap & Member & Address & Slot & x & next & Get & Hist & Keeps).
    assert (Regions : m_regions next = m_regions m).
    { destruct (SelectCursorRead.advanced m p k n x next Kind Size Get) as (_ & -> & _). reflexivity. }
    destruct (cursor_intact _ (PacketTransfer.physical c) _ _ _ _ _ _ _ _ _ _ Input Get (protected_at _ _ _ _ _ _ _ _ Actual)
      (eq_trans TLS (eq_trans Thread T)) (proj1 Range) Low ltac:(change (top u+16 <= stack outer); lia) NZ Storage Conv (Head _ Loan)) as [Keep Origin].
    destruct (BufferedAfter.returned w md os rt a c inner s f st locals cs b (lead ++ ins) j m fuel u t pl rc ls K ro K ro st arrays
      Valid Setup (linked_origins _ _ H) Fn Anchor Heap Scanned State Map Chain Parents Plan Ctx Framed Body Protect NZ Low ltac:(lia)
      (proj1 Range) Keep (or_introl Origin) ltac:(unfold growth; auto) Live All)
      as (Protected & Back & Active & Susp & Current & Slots).
    destruct (BufferedCursorHeap.cursor_retained w md c l (at_inst f (after_poll st t) locals cs b (lead ++ ins) j next fuel) v t K ro arrays rt
      Ready H ValidCall Loan Call Prefix Actual Storage Regions Hist Keeps) as [New Lock].
    apply (Done t base x next Cap Member Address Slot Get Regions Protected Back); [destruct Active; now constructor|exact New| | | |exact Lock].
    + intros name ptr Class Need Free Read e Lower. eapply home_change; [exact (Current name ptr Class Need Free Read e Lower)|exact Regions|auto|auto|auto|intros; now split].
    + destruct (suspended_at _ _ _ _ _ _ _ _ Active) as (links & Later & Saved).
      apply Swap in Susp. apply Swap. eapply waiting_intro; [exact Later|exact (here _ _ _ _ _ _ _ _ Active)|].
      eapply waiting_change; [exact Later|exact (waiting_at _ _ _ _ _ _ _ _ _ Later (here _ _ _ _ _ _ _ _ Active) Saved Susp)|exact Regions| |intros; now split|auto].
      destruct Input as (_ & _ & Heap0 & _ & Lower & _).
      destruct (SelectCursorRead.advanced m p k n x next Kind Size Get) as (_ & Eq & _).
      unfold va_arg_res in Get. destruct (access_res m (ptr_addr p) (ptr_cap p) 8 Read 8) as [[[]| |]|] eqn:Pass; try discriminate.
      destruct (retained_range _ _ _ _ _ _ _ _ 8 _ _ Heap0 Lower ltac:(lia) Pass) as (cursor_id & cursor_obj & ECursor & CursorKept & CursorFound & CursorLo & CursorHi & _).
      eapply SelectPointerDemand.written_rows; [exact CursorKept|exact CursorFound|exact Regions|].
      intros loc Outside. rewrite Eq. cbn [at_inst lc_mem store_bytes m_bytes m_aux]. destruct ((ptr_addr p <=? loc) && (loc <? ptr_addr p+8))%bool eqn:InsideRange; [|auto].
      rewrite Bool.andb_true_iff,Z.leb_le,Z.ltb_lt in InsideRange. lia.
    + unfold mapped_slots,slot_words,classified,mapped_aux,aux_rows. now rewrite Regions.
Qed.
