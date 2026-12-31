(** A pointer argument has an address and a [[lower]]. The helper
    advances the list before either read. The updated list therefore
    determines which pointer the caller must retain. *)
From Backend Require BufferedLane BufferedMoves.
From Backend Require BufferedBase BufferedFrame BufferedOrigin FixedPublic FixedSender.

From Stdlib Require Import List ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics.
From Backend Require Import SelectFootprint SelectRouting Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64File Amd64Labels Located LocatedAllocation
  SelectRep SelectFile Gimso EmitInst SelectRetained SelectDriver SelectRoutes SelectCompare SelectInv
  LocatedNeed SelectTyped SelectTerms SelectAllocForm SelectLiveness SelectPointerFrame SelectSpill
  SelectALU SelectCursorResult SelectCursorShadow SelectCursorPayload SelectRuntimePoll SelectShadowKeep
  Amd64AuditCompiler Amd64Checks SelectWindows SelectMap SelectRootedReload SelectCarry SelectLayout SelectStack.
From Backend Require SelectRuntime SelectPair SelectForwardKeep SelectCursorStep SelectCursorRead.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

From Backend Require RootSaved RootKind RootPaths RootReadFacts RootPush PacketRoot PacketTransfer ColdOrigin ProviderRoot ProviderLoan.

Section File.
Context {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (mode : routing a).
Let lo := layout_of md.
Context (post : function_call -> lconfig -> nat -> machine -> Prop).
Let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md) post.

Lemma pointer_tail {how : BufferedOrigin.binding} x c inner s st locals cs b lead trail rest j m next fuel d q p pc t (K : SelectFootprint.tracked) ro arrays base value none have :
  let f := fn x in let pm := lo_place lo f in let seq := Let d P VaArg [Tmp q] :: trail ++ rest in
  let l := cursor f st locals cs b (lead ++ seq) j m fuel in let cur := cursor f st locals cs b seq j m fuel in
  let after := cursor f (after_poll st t) locals cs b (lead ++ seq) j next fuel in
  let addr := align_up (load_bytes m (ptr_addr p) 8) 8 in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  SelectRuntime.honest w rt -> BufferedBase.setup w md c inner -> reached md ge c l ->
  In x (items md) -> result_ok x d = true -> local_objects f = [] ->
  prepared_insts lead = [] -> prepared_insts trail = [] -> lookup q (view pm st) = Some (WPtr p) ->
  cursor_read (lf_at (lc_frame cur)) (view pm st) m addr 8 Read ->
  aux_at m (ptr_addr p) = object_cap base (ro base) -> K base ->
  get_reg S64 RAX t = addr -> get_reg S64 RDX t = (if arrays base =? 0 then 0 else arrays base + (addr-Values.addr base)) ->
  va_arg_res P p m = Some (RVal value,next) -> m_regions next = m_regions m ->
  BufferedBase.anchor w md os a how c inner t -> FixedSender.backed c t -> active_frame w md os a inner s after t -> retained_on w md c after t K ro arrays ->
  demands w md K next ro t (lc_frame l) (get_reg S64 RBP t) [] -> suspended_demands w md c after t K ro ->
  mapped_slots w (call_machine c) K next t -> SelectRuntime.lock_state w (bytes t) (tls (call_machine c)) = SelectRuntime.released ->
  unique_labels (output_lines os) = true ->
  placed_at (output_lines os) pc (shadow_lines none have ++ [fetch false] ++ rflight_store (context x) d) ->
  (forall h, (pc < h < pc + 13)%nat -> cuts os md h = false) ->
  (forall out v, let last := cursor f out locals cs b rest j next fuel in
    local_path ge lo [d] l last -> BufferedBase.anchor w md os a how c inner v -> active_frame w md os a inner s last v -> FixedSender.backed c v -> resident w md c last v ->
    run (PacketTransfer.physical c) (cuts os md (pc+13)%nat) last (pc+13)%nat v) -> run (PacketTransfer.physical c) false cur pc t.
Proof.
  intros f pm seq l cur after addr Valid Plain Reads Env Honest Setup Path X Dest Objects Lead Trail Word Allowed Cap Member
    AX DX Get Regions Anchor Map Frame Heap Live Wait Scanned Free Unique Here Open Exit.
  pose proof (BufferedBase.public _ _ _ _ Setup) as Ready.
  destruct Ready as [Test [bind Facts]]. pose proof (FixedPublic.inputs _ _ _ _ Valid Facts) as Inputs. assert (Ready : BufferedBase.ready w md c) by (split; [exact Test|now exists bind]).
  pose proof (BufferedBase.private_root _ _ _ _ Setup) as Parent.
  destruct (BufferedFrame.frame _ _ _ _ _ _ _ _ _ Anchor (bounds_at _ _ _ _ _ _ _ _ Frame)) as (Bounds & Saved).
  pose proof (proj1 Parent) as Below.
  destruct Parent as (_ & _ & TLS & Limit & Top & _).
  pose proof (BufferedBase.preserve _ _ _ Ready) as Preserve.
  destruct (BufferedBase.limits _ _ _ Ready) as (_ & Apart & _).
  destruct (suspended_at _ _ _ _ _ _ _ _ Frame) as (ls & Chain & Parents).
  destruct (SelectStack.chain_bounds _ _ _ _ _ _ Chain) as (High & Lim & Thread).
  set (phys := PacketTransfer.physical c).
  destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At.
  destruct (SelectCursorRead.pointer_slot m p K ro arrays base Member Cap phys value next t Get (objects_at _ _ _ _ _ _ _ _ Heap))
    as (lw & Result & Access & Lower & Slot).
  fold addr in Result,Access,Lower,Slot. rewrite Result in Get.
  destruct (pair_layout md x d Valid X Dest) as (off & Temp & Only & LD & _ & _ & Sep & _).
  destruct (pair_cells pm st (after_poll st t) d off (read_at S64 (bytes t) addr) (aux_at next addr) Temp Only LD Sep)
    as (_ & out & _ & _ & _ & _ & Write).
  pose proof (SelectCursorStep.advanced md ge f st locals cs b d q P (trail ++ rest) j m fuel p Word t out _ _ Get Write) as Step.
  destruct (SelectCursorRead.advanced m p P 8 _ _ (or_intror (or_intror eq_refl)) eq_refl Get) as (Pass & Stored & _).
  pose proof (SelectCursorRead.cursor_root m p K ro base Member Cap 8 next t Regions Pass) as Authority.
  assert (ReadNext : access_res next addr (aux_at m (ptr_addr p)) 8 Read 8 = Some ok) by (rewrite Stored; exact Pass).
  destruct (retain_read w md c after t K ro arrays base _ addr lw Heap Authority Cap ReadNext Lower)
    as (more & arr & Grow & Handles & OldLive & Keep & Root).
  { destruct Slot as [(_ & _ & Empty)|(NZ & _ & _ & Eq & _)]; [now left|right; now split]. }
  destruct (placed_split _ _ _ _ Here) as [First Tail]. change (placed_at (output_lines os) (pc+10)%nat ([fetch false] ++ rflight_store (context x) d)) in Tail.
  destruct (placed_split _ _ _ _ Tail) as [Load Save].
  refine (shadow a phys lo cur mode ge (cuts os md) _ pc t none have _ lw Unique First ltac:(intros; apply Open; lia) Step _ _).
  - rewrite DX. destruct Slot as [(Zero & Empty & _)|(NZ & Range & Rest)].
    + rewrite Zero. now left.
    + rewrite (proj2 (Z.eqb_neq _ _) NZ). right. split; [lia|]. destruct Rest as (Access' & _ & More'). now split.
  - intros u Same A C. rewrite AX in A. rewrite Open by lia.
    destruct (payload_move a phys lo cur t u addr false Allowed Access Same A) as (v & Move & Stable & Value & Reg).
    assert (Trace : trace a phys lo cur [fetch false] u (eq v)).
    { exact (trace_prefix a phys lo cur _ _ _ [] (eq v) Move eq_refl). }
    refine (SelectPair.run_trace_by a mode ge lo (cuts os md) _ phys cur _ _ _ _ _ Trace Load ltac:(cbn [List.length]; intros; apply Open; lia) _).
    { intros line [<-|[]] state. apply ordinary_here. discriminate. }
    intros z <-.
    refine (write_pair w md os a ge mode _ x phys inner s st [Tmp q] (after_poll st t) locals cs b [] trail rest j m next fuel VaArg d _ t v
      (aux_at next addr) Valid X Dest Bounds _ Stable eq_refl Trail Regions _ Save ltac:(cbn [List.length]; apply Open; lia) _).
    + destruct Frame; now constructor.
    + intros final Wrote. rewrite Value in Wrote. exact (SelectCursorStep.advanced md ge f st locals cs b d q P _ j m fuel p Word t final _ _ Get Wrote).
    + intros final r dest last D More Active M Private Update _. rewrite Reg,C in Update.
      assert (Local : local_path ge lo [d] l last).
      { eapply rt_trans; [exact (local_locations ge lo [d] f st locals cs b lead seq j m fuel Lead)|exact More]. }
      destruct (carry_path_member _ _ _ _ _ _ Valid Plain Reads Env (proj1 Inputs) Path Local) as (_ & _ & Carry).
      destruct (reached_live_member _ _ _ _ Valid Plain Reads Env (proj1 Inputs) Path) as (state & Link & _ & History).
      assert (Kept : retained_on w md c (cursor f st locals cs b (lead ++ seq) j next fuel) t more ro arr) by (destruct Keep; now constructor).
      destruct (pair_frame_by w md os a c inner s f st (after_poll st t) final locals cs b (lead ++ seq) rest j next fuel t r K more ro arr dest lw _ _ _
        Valid At (SelectRuntime.linked_origins _ _ Honest) Scanned Preserve (Z.lt_le_incl _ _ Below) TLS Top Bounds ltac:(lia) Frame Plan Ctx Live Wait Free Active M Private Grow Handles OldLive Kept Root Update (or_introl Objects))
        as [Frame' (H & Current & Susp)].
      * intros n e Class Need SlotN Ne. assert (Other : ~ In n [d]).
        { intros [E|[]]. subst n. change (pm_lower pm d = HSlot dest) in D. change (pm_lower pm d = HSlot e) in SlotN. congruence. }
        destruct (Carry n Need Class Other e SlotN) as [Old _].
        split; [exact Old|exact (needed_pointer_inputs _ _ _ _ _ _ Valid Plain Env Inputs Link History Class Old)].
      * cbn [List.length]. replace (S (S (pc+10+1))) with (pc+13)%nat by lia.
        apply (Exit final r Local (Saved r Private) Frame'); [unfold FixedSender.backed; now rewrite M|]. exists more,ro,arr. split; [exact H|].
        split; [apply empty_locals; exact Objects|]. split; [|exact Susp]. apply at_cut; [|exact Current].
        destruct (RootPush.reached_ready _ _ _ _ Valid Plain Reads Env (proj1 Inputs) Path) as [_ [defs R]].
        exact (SelectForwardKeep.past_helper f defs b lead (Let d P VaArg [Tmp q]) trail rest j R ltac:(discriminate) Trail).
Qed.
End File.
