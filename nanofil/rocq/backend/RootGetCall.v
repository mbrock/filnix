(** A [[getter]] borrows space below the private frame. The caller
    must show that the loan protects its saved registers and stack
    words, then recover the frame from the getter's return contract. *)

From Stdlib Require Import List Bool String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Backend Require Import SelectFootprint Asm Plan Layout Regs EmitData Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64GetterLayout Amd64GetterCache Amd64GetterCold
  Amd64Checks Amd64NativeHeap Amd64File Amd64AuditDecode Amd64LoopGuard Amd64AuditTransfer
  Amd64AuditRegisters Amd64Labels Amd64AuditCompiler Amd64Compiled Amd64StaticUsesLines Located LocatedAllocation
  Gimso SelectTerms SelectRep SelectRuntime SelectRetained SelectFile SelectFragment SelectReturn SelectCall
  SelectDriver SelectStack SelectGetter SelectHelper SelectCold SelectGetterCall SelectGetterFrame
  SelectInv SelectCopy SelectRuntimePoll SelectCollect SelectPoll SelectFunctionGet SelectGetterForm SelectMap SelectMapHelper SelectMoves.
From Backend Require SelectTrace SelectPollFrame SelectSuspended SelectAuxGetter SelectAuxKeep SelectAuxOrigin SelectMapActive SelectMapOrigin SelectMapStack.
From Backend Require Import SelectRouting.
From Backend Require SelectAtomicFrame SelectAlias SelectWeak SelectImportSegment SelectRun OpenLocated.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require RootSaved PacketRoot RootScan ProviderRoot ColdOrigin RootScanGetter RootAfter RootGetCore RootKind PacketTransfer BufferEntry FunctionImage.
From Backend Require Import SelectGetterRoots SelectMapKeep.
Theorem getter_roots_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt os} (a : addresses rt (output_lines os)) c inner ge (mode : routing a) rep pc u w md K ro arrays n (remote : bool) s f st locals cs b ins j m fuel pl rc :
  let outer := call_machine c in let sy := Abi.module_symbols md in let pm := function_placement sy f in
  let l := at_inst f st locals cs b ins j m fuel in
  let run := run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge (layout_of md) (cuts os md) rep c in
  validated md -> plain_module md -> no_dropped_reads md -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true -> environment_of md rt ge -> honest w rt -> RootSaved.setup w md c inner ->
  returns_outside a c /\ RootKind.support w md os a mode c ->
  RootKind.anchor w md os a c inner u -> RootGetCore.at_state OutsideStep result w md os a ge mode c n remote rep l ->
  In (IFunc f) md -> Abi.lower_function sy f = Some pl ->
  allocated_context sy f pl = Some rc -> SelectPollFrame.check pm rc = true ->
  active_frame w md os a inner s l u -> PacketRoot.backed c u -> retained_on w md c l u K ro arrays ->
  demands w md K m ro u (lc_frame l) (get_reg S64 RBP u) [] -> suspended_demands w md c l u K ro ->
  mapped_slots w outer K m u -> lock_state w (bytes u) (tls outer) = released -> tls u = tls s ->
  symbol_address rt (origin_label (name_text (fn_name f)) "c") = Some (reg64_at u RSI) ->
  reaches mode c pc u -> nth_error (output_lines os) pc = Some (ins0 "call" [get_operand remote n]) ->
  (S pc < List.length (output_lines os))%nat ->
  (forall t x cap K' ro' arr, let next := at_inst f (after_poll st t) locals cs b ins j m fuel in
    lookup n (ge_globals ge) = Some (mkPtr x cap) ->
    RootKind.anchor w md os a c inner t ->
    get_reg S64 RAX t = x -> get_reg S64 RDX t = x -> PacketRoot.backed c t -> active_frame w md os a inner s next t ->
    retained_on w md c l t K' ro' arr -> demands w md K' m ro' t (lc_frame l) (get_reg S64 RBP t) [] ->
    suspended_demands w md c l t K' ro' -> mapped_slots w outer K' m t -> lock_state w (bytes t) (tls outer) = released ->
    home_lower w K' m ro' t x cap ->
    (forall h obj, K' h -> object_region h (m_regions m) = Some obj -> r_kind obj = Stack -> K h) ->
    (SelectLocalState.live w md c l u -> local_roots w md c l u K ro -> SelectLocalHomes.local_homes w md c l u K' ro') ->
    (forall d, slot_ok rc s u d -> contents s t d = contents s u d) ->
    run (cuts os md (S pc)) l (S pc) t) -> run false l pc u.
Proof.
  intros outer sy pm l run Valid Plain Reads Built Unique Env H Setup Out Anchor Core Fn Plan Ctx Check State Map Heap Live Wait Scanned Free TLS Symbol Reach Line Size Done.
  pose proof (RootSaved.ready _ _ _ _ Setup) as Ready.
  pose proof (ColdOrigin.source_preservation w md c (proj2 (ColdOrigin.source_entry _ _ _) (or_intror Ready))) as Preserve.
  pose proof (ProviderRoot.below _ _ (RootSaved.root _ _ _ _ Setup)) as Below.
  destruct (RootSaved.root _ _ _ _ Setup) as (_ & (_ & _ & _ & _ & T & Lim & Top & _) & _).
  destruct (RootSaved.limits _ _ _ _ Setup) as (Floor & Apart & _).
  fold outer in Below,T,Lim,Top,Apart,Floor. unfold stack_slack in Floor,Apart.
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Parents).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & Thread).
  destruct (here _ _ _ _ _ _ _ _ State) as (pl' & rc' & P & C & Body).
  change (Abi.lower_function sy f = Some pl') in P. change (allocated_context sy f pl' = Some rc') in C.
  rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
  destruct (RootScanGetter.scan w md os a c inner s l u K ro arrays pl rc Valid Plain Reads H Setup Fn Plan Ctx Check State Map Heap Scanned Live Wait Free TLS Symbol)
    as (Passed & Range & Align & Protect & NZ & End & Kept & Now & Older & Entry & Small & Trace).
  pose proof (proj1 (proj2 (proj2 Entry))) as Low.
  assert (Framed : rc_framed rc = true) by (unfold SelectPollFrame.check in Check; rewrite !andb_true_iff in Check; tauto).
  pose proof (body_frame _ _ _ _ _ Body) as Frame.
  assert (LimitNow : limit u = limit outer).
  { unfold limit at 1. rewrite TLS. exact (eq_trans (current_limit _ _ _ _ _ _ _ _ State) (eq_trans Limit Lim)). }
  refine (Core pc u _ ro arrays Valid Built Unique Env H Ready Out Reach Line Size _ Kept Entry _ _).
  - unfold FunctionImage.room. cbv zeta. fold outer in Range |- *. split; [lia|]. split; [exact Align|]. split; [exact LimitNow|]. split; [lia|]. split; [lia|].
    intros off I. assert (8 <= off <= 32) by (destruct I as [<-|[<-|[<-|[<-|[]]]]]; lia).
    apply (RootScan.stack_word w md c u _ Ready Map); fold outer; unfold stack_slack; lia.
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
    destruct (RootAfter.returned w md os rt a c inner s f st locals cs b ins j m fuel u t pl rc ls _ ro K' ro' st arrays Valid Setup (linked_origins _ _ H) Fn Anchor Kept Small State Map Chain Parents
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
