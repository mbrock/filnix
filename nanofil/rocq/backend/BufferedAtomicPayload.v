(** The atomic store helper reads its arguments before it may collect.
    We recover them from the caller's saved homes a second time with
    the smaller set of objects that the [[root]] slots kept alive. *)
From Backend Require BufferedBase BufferedFrame FixedSender.
From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs EmitInst Fuse Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditCompiler Amd64StaticUsesLines Amd64LoopGuard
  Amd64AuditDecode Amd64AuditRegisters Amd64AuditTransfer Amd64Checks Amd64NativeReuseSetup Amd64Published
  Located LocatedAllocation LocatedTyped Gimso SelectTerms SelectRep SelectStack SelectInv SelectDriver SelectReturn
  SelectRuntime SelectRetained SelectRuntimePoll SelectPoll SelectCopy SelectFile SelectFragment SelectMoves
  SelectStoreState SelectStoreSlow SelectRouting SelectRootedReload SelectCompare SelectAccessStep SelectClearPayload
  SelectClearStep SelectAtomicStoreSetup SelectAtomicStoreFrame SelectAtomicUpdate SelectAtomicAfter
  SelectFootprint Amd64NativeHeap SelectLiveness.
From Backend Require SelectPollPath SelectLocalKeep.
From Backend Require RootSaved PacketRoot ProviderRoot BufferEntry RootPush.
From Backend Require Import BufferedStoreState BufferedStoreSlow BufferedAtomicStoreSetup BufferedAtomicStoreFrame BufferedAtomicUpdate RootAtomicAfter.
From Backend Require RootPollMoves.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Theorem atomic_payload_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md os {rt}
    (a : addresses rt (output_lines os)) (mode : routing a) ge rep x c inner s st last locals cs b ins
    locs rest j m fuel u K ro arrays p addr base obj q val block index pc :
  let f := fn x in let rc := context x in let lo := layout_of md in let pm := lo_place lo f in
  let l := cursor f st locals cs b ins j m fuel in
  let raw := RawStorePointer 0 val (Tmp q) Validate.atomic_store_effects in
  let before := cursor f last locals cs b (raw :: locs ++ rest) j m fuel in
  let lines := rpointer_store_effect rc block index val (Tmp p) AtomicWrite in
  let cut := cuts os md in let run := run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo cut rep c in
  store_site_by a mode w md c inner f (lowered x) rc base m -> BufferedBase.setup w md c inner -> program_environment md ge -> reached md ge c l ->
  pending_store a w md c inner s l base ro K arrays u -> get_reg S64 RAX u = addr -> get_reg S64 RCX u = Values.addr base ->
  object_region base (m_regions m) = Some obj -> pointer_position (Values.addr base) obj addr ->
  ro base = false -> access_res m addr (Obj base) 8 Write 8 = Some ok ->
  prepared_insts locs = [] -> pm_home pm q = HGhost q false -> (forall k, In (q,k) (pm_temps pm) -> k = A) ->
  local_path ge lo [] l before -> only_ghosts st last -> lookup q (view pm last) = Some (WPtr (mkPtr addr (Obj base))) ->
  raw_address addr 0 = addr -> reaches mode c pc u -> placed_at (output_lines os) pc lines ->
  (forall i, (pc < i < pc+6)%nat -> cut i = false) -> stored_source x val -> (reached md ge c before -> located_operands lo before) ->
  (forall t value tag, let next := cursor f (after_poll last t) locals cs b rest j (store_atomic m addr (mkPtr value tag)) fuel in
    local_path ge lo [] l next -> BufferedFrame.intact c inner t -> FixedSender.backed c t -> active_frame w md os a inner s next t -> resident w md c next t ->
    SelectLocalKeep.local_words rc (allocated_placement f (lowered x) rc) s u t -> run (cut (pc+6)%nat) next (pc+6)%nat t) ->
  run false l pc u.
Proof.
  intros f rc lo pm l raw before lines cut run Site Ready Env Reach Pending AX CX Found Pos RW Pass Skip Ghost Class Path Only Word Fits Machine Here Inside Good Typed Exit.
  pose proof Site as [Valid Plain Reads Built H Setup Out Fn Plan Ctx Poll _].
  pose proof (BufferedBase.member _ _ _ (BufferedBase.public _ _ _ _ Ready)) as MemberFn.
  pose proof (proj1 (BufferedBase.private_root _ _ _ _ Ready)) as Below.
  destruct (BufferedBase.private_root _ _ _ _ Ready) as (_ & _ & T & Lim & _).
  assert (Pm : pm = allocated_placement f (lowered x) rc).
  { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
  assert (Source : forall v J, pending_store a w md c inner s l base ro K arrays v ->
    demands w md J m ro v (lc_frame l) (get_reg S64 RBP v) [] ->
    exists lw value tag, source_at rc s v val lw value /\ home_lower w J m ro v lw tag /\
      0 <= value < 2^64 /\ forall t, value_x ge (view pm (after_poll last t)) P val = Some (WPtr (mkPtr value tag))).
  { intros v J State Live. destruct (RootPollMoves.follow _ _ _ _ _ _ J m ro v Valid Plain Reads Env MemberFn Reach Path Live) as (_ & There & Need).
    eapply stored_words; [exact Pm|exact Good|exact (Typed There)|exact Only|exact (pending_body _ _ _ _ _ _ _ _ _ _ _ _ _ _ State Plan Ctx)|exact Need|].
    change (forall n off, In (n,P) (pm_temps pm) -> occupies pm n P (HSlot off) -> slot_ok rc s v off).
    rewrite Pm. intros n off. exact (slots _ _ _ _ _ _ _ _ (running _ _ _ _ _ _ _ _ _ _ _ _ State) _ _ n P off Plan Ctx). }
  refine (setup_store_by a mode ge md rep c inner l pc u w s base ro K arrays (lowered x) rc block index val (Tmp p) Site Pending Machine Here Inside _ _).
  - intro State. destruct (Source _ K State ltac:(rewrite (proj1 (body_frame _ _ _ _ _ (pending_body _ _ _ _ _ _ _ _ _ _ _ _ _ _ State Plan Ctx))); exact (current_roots _ _ _ _ _ _ _ _ _ _ _ _ State))) as (lw & value & tag & Src & _). now exists lw,value.
  - intros v lw value Src State Bytes TLS RSI RDX RCX R8 At Line. rewrite AX in RSI. rewrite CX in RDX.
    pose proof (pending_body _ _ _ _ _ _ _ _ _ _ _ _ _ _ State Plan Ctx) as Body.
    pose proof State as [Active Intact Back Heap Live Wait Scanned Free Dest [Private [Alive Point]]].
    pose proof (body_frame _ _ _ _ _ Body) as Frame. pose proof (proj1 Frame) as BP.
    destruct (suspended_at _ _ _ _ _ _ _ _ Active) as (ls & Chain & Parents).
    destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & Thread).
    pose proof (area _ _ _ _ _ _ _ _ Active _ _ Plan Ctx) as Area.
    eapply (atomic_frame_by a c inner ge mode rep _ v w md K ro arrays s f st (after_poll st v) locals cs b ins j m fuel (lowered x) rc);
      [exact Valid|exact Plain|exact Reads|exact Built|exact H|exact Ready|exact Out|exact Fn|exact Plan|exact Ctx|exact Poll|
       exact Active|exact Back|exact Heap|now rewrite BP|exact Wait|exact Scanned|exact TLS|exact At|exact Line|].
    intros J Input Loan Prefix Sub Kept Roots Now Trace Recover.
    destruct (Source v J State Now) as (z & y & tag & Other & Home & Range & Eval).
    destruct (same_source _ _ _ _ _ _ _ _ Src Other) as [<- <-].
    assert (Member : J base) by (apply Dest; now rewrite <- BP).
    assert (Root : lower_on J m ro v (reg64_at v Amd64Machine.RDX) (Obj base)).
    { unfold reg64_at. rewrite RDX. left. left. split; [|right; exists base; rewrite RW; auto].
      pose proof (RegionRoot m ro base obj Found) as R. now rewrite RW in R. }
    set (mem := store_atomic m addr (mkPtr value tag)).
    set (post := cursor f last locals cs b rest j mem fuel).
    pose proof (update_pair w md c l post v rt false J ro arrays (Obj base) addr 0 (mkPtr value tag) (BufferedBase.public _ _ _ _ Ready) H Kept Root Pass Roots Prefix
      ltac:(change (limit (call_machine c) <= stack v + 0); pose proof (exit_limit _ _ _ Area); pose proof (proj1 (proj2 Frame)); lia)
      (eq_trans TLS (eq_trans Thread T)) RSI I (eq_sym RCX) ltac:(unfold reg64_at; now rewrite R8) Input Loan eq_refl) as Update.
    destruct (call_helper rt (update_name false) v) as [t|] eqn:Call; [|exact Update].
    intros Storage AtNext. destruct Update as (Conv & Stack & Lock & More & arr & Grow & Handles & Old & Ret & _).
    rewrite Z.add_0_r in Stack.
    assert (Saved : BufferedFrame.intact c inner t).
    { intros y Range0. rewrite <- Intact by exact Range0. apply Stack.
      - unfold BufferedFrame.window in Range0. pose proof (proj1 (proj2 Frame)). pose proof (exit_nonneg _ _ _ Area). unfold at_slot in *. lia.
      - destruct (BufferedBase.limits _ _ _ (BufferedBase.public _ _ _ _ Ready)) as (_ & Apart & _).
        pose proof (proj1 (proj2 (BufferedBase.private_root _ _ _ _ Ready))). unfold BufferedFrame.window in Range0. lia. }
    destruct (Recover t Storage Conv Stack) as (Map & After & Older & Live' & Rows).
    assert (Current : active_frame w md os a inner s (physical l t) t).
    { eapply normalize with (st:=after_poll (after_poll st v) t); [exact Setup|exact After|].
      intros [r| |] X Y; try reflexivity. destruct r; try reflexivity; congruence. }
    assert (Words : frame_words rc s v t).
    { intros d D. apply read_at_agree. intros i I. cbn in I. pose proof (exit_apart _ _ _ Area).
      pose proof (proj1 (proj2 Frame)). unfold at_slot in *. apply Stack; lia. }
    destruct (keep_private a w md c inner s l ro J v t Active (here _ _ _ _ _ _ _ _ Current) (Trace Alive Private) Alive Point
      (proj1 (proj2 (proj2 (proj2 (proj2 Storage))))) ltac:(intros pl r g P C; change (Abi.lower_function (Abi.module_symbols md) f = Some pl) in P;
        rewrite Plan in P; injection P as <-; change (allocated_context (Abi.module_symbols md) f (lowered x) = Some r) in C;
        rewrite Ctx in C; injection C as <-; intros d Safe _ _; apply Words; exact (slot_range _ _ _ _ Safe))) as (Local & Installed & _).
    set (next := cursor f (after_poll last t) locals cs b rest j mem fuel).
    assert (Full : local_path ge lo [] l next).
    { eapply rt_trans; [exact Path|exact (clear_path ge md f last locals cs b locs rest j m fuel val q addr (Obj base) t value tag true Skip Ghost Class Word Fits (Eval t) Pass)]. }
    destruct (RootPollMoves.follow _ _ _ _ _ _ J m ro t Valid Plain Reads Env MemberFn Reach Full Live') as (Reached & _ & Need).
    assert (Dem : body_demands w md next t More ro).
    { apply (at_cut w md c next t More ro).
      - destruct (RootPollMoves.follow _ _ _ _ _ _ J m ro v Valid Plain Reads Env MemberFn Reach Path Now) as (_ & There & _).
        destruct (RootPush.reached_ready _ _ _ _ Valid Plain Reads Env MemberFn There) as [_ [D R]].
        exact (SelectForwardKeep.past_helper f D b [] raw locs rest j R ltac:(discriminate) Skip).
      - intros name ptr InT Needed Not Read off Slot. eapply home_change; [exact (Need name ptr InT Needed Not Read off Slot)|reflexivity|auto|exact Handles|auto|intros; now split]. }
    destruct (atomic_after w md os a x c inner s st locals cs b ins rest j m fuel t J ro More arr last addr value tag base obj Plan Ctx Current Only
      ltac:(destruct Ret; constructor; assumption) Older Rows (eq_trans Lock Free) Member Found Pos Grow Handles Old Dem Local Installed) as [Final Resident].
    exists next. split; [exact Reached|]. replace (S (pc+5)) with (pc+6)%nat by lia.
    apply (Exit t value tag Full Saved Map Final Resident). intros d Safe _ _. rewrite (Words d (slot_range _ _ _ _ Safe)). unfold contents. now rewrite Bytes.
Qed.
