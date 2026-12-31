(** A scalar argument replaces one register or one spill slot. No
    pointer result needs a new [[lower]]. We carry each pointer that
    the caller still needs across the list update and the final move. *)
From Backend Require BufferedLane BufferedMoves.
From Backend Require BufferedBase BufferedFrame BufferedOrigin FixedSender.

From Stdlib Require Import List ZArith Lia Relations String Bool.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Backend Require Import SelectFootprint SelectRouting Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64File Amd64AllocatedHome Located LocatedAllocation
  SelectRep SelectFile Gimso EmitInst SelectRetained SelectDriver SelectRoutes SelectCompare SelectInv
  LocatedNeed SelectTyped SelectTerms SelectAllocForm SelectLiveness SelectSpill SelectMoves SelectFragment
  SelectALU SelectCursorPayload SelectRuntimePoll SelectLoadForm SelectLoad SelectLet SelectScalar
  Amd64AuditCompiler Amd64Checks Amd64StaticUsesLines SelectWindows SelectMap SelectCarry SelectLayout SelectStack.
From Backend Require SelectRuntime SelectPair SelectForwardKeep SelectCursorStep SelectCursorRead LocatedCuts.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

From Backend Require RootSaved RootKind RootPaths RootPush PacketRoot PacketTransfer ColdOrigin RootMoves RootRecovery RootLane.

Section File.
Context {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (mode : routing a).
Let lo := layout_of md.
Context (post : function_call -> lconfig -> nat -> machine -> Prop).
Let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md) post.

Lemma scalar_tail {how : BufferedOrigin.binding} x c inner s st locals cs b lead trail rest j m next fuel d q p k pc t (K : SelectFootprint.tracked) ro arrays base value :
  let f := fn x in let pm := lo_place lo f in let rc := context x in let seq := Let d k VaArg [Tmp q] :: trail ++ rest in
  let l := cursor f st locals cs b (lead ++ seq) j m fuel in let cur := cursor f st locals cs b seq j m fuel in
  let after := cursor f (after_poll st t) locals cs b (lead ++ seq) j next fuel in
  let addr := align_up (load_bytes m (ptr_addr p) 8) 8 in let half := class_eqb k W in
  let n := Z.of_nat (size_bytes (width half)) in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  SelectRuntime.honest w rt -> BufferedBase.setup w md c inner -> reached md ge c l -> frame_ready l ->
  In x (items md) -> (k = W \/ k = L \/ k = Double) -> temp x d k = true -> kept x d = true ->
  temp_is_w rc d = half -> has_location rc d = true -> local_objects f = [] ->
  prepared_insts lead = [] -> prepared_insts trail = [] -> lookup q (view pm st) = Some (WPtr p) ->
  cursor_read (lf_at (lc_frame cur)) (view pm st) m addr n Read ->
  aux_at m (ptr_addr p) = object_cap base (ro base) -> K base -> get_reg S64 RAX t = addr ->
  va_arg_res k p m = Some (RVal value,next) -> m_regions next = m_regions m ->
  BufferedBase.anchor w md os a how c inner t -> FixedSender.backed c t -> active_frame w md os a inner s after t -> retained_on w md c after t K ro arrays ->
  demands w md K next ro t (lc_frame l) (get_reg S64 RBP t) [] -> suspended_demands w md c after t K ro ->
  mapped_slots w (call_machine c) K next t -> SelectRuntime.lock_state w (bytes t) (tls (call_machine c)) = SelectRuntime.released ->
  placed_at (output_lines os) pc (fetch half :: rstore_key rc "rax" (KTmp d)) -> cuts os md (S pc) = false ->
  (forall out v, let last := cursor f out locals cs b rest j next fuel in
    local_path ge lo [d] l last -> BufferedBase.anchor w md os a how c inner v -> active_frame w md os a inner s last v -> FixedSender.backed c v -> resident w md c last v ->
    run (PacketTransfer.physical c) (cuts os md (S (S pc))) last (S (S pc)) v) -> run (PacketTransfer.physical c) false cur pc t.
Proof.
  intros f pm rc seq l cur after addr half n Valid Plain Reads Env Honest Ready Path Control X Kind Temp Kept Wide Place Objects
    Lead Trail Word Allowed Cap Member AX Get Regions Anchor Map Frame Heap Live Wait Scanned Free Here Open Exit.
  pose proof (BufferedBase.public _ _ _ _ Ready) as Initial.
  pose proof (BufferedBase.member _ _ _ Initial) as Fn.
  pose proof (BufferedBase.preserve _ _ _ Initial) as Preserve.
  destruct (BufferedFrame.frame _ _ _ _ _ _ _ _ _ Anchor (bounds_at _ _ _ _ _ _ _ _ Frame)) as (Bounds & SaveAnchor).
  set (phys := PacketTransfer.physical c).
  destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At.
  assert (Size : va_cell k = Some (n,8)) by (unfold n,half; destruct Kind as [->|[->| ->]]; reflexivity).
  destruct (SelectCursorRead.advanced m p k n _ _ ltac:(tauto) Size Get) as (Pass & Stored & Value).
  pose proof (SelectCursorRead.cursor_root m p K ro base Member Cap n next t Regions Pass) as Authority.
  assert (ReadNext : access_res next addr (aux_at m (ptr_addr p)) n Read 8 = Some ok) by (rewrite Stored; exact Pass).
  destruct (retained_load _ _ _ _ _ _ _ _ _ _ _ (width half) (retained_heap _ _ _ _ _ _ _ _ Heap) Authority (Z.le_refl _) ReadNext) as [Access Data].
  set (z := read_at (width half) (bytes t) addr).
  assert (Eq : value = WInt z).
  { rewrite Value. unfold z. change (read_at (width half) (bytes t) addr = load_bytes next addr n) in Data. rewrite Data.
    destruct Kind as [->|[->| ->]]; reflexivity. }
  rewrite Eq in Get.
  destruct (payload_move a phys lo cur t t addr half Allowed Access ltac:(repeat split; auto) AX) as (u & Move & Same & Reg & _).
  change (get_reg S64 RAX u = z) in Reg.
  destruct (placed_cons _ _ _ _ Here) as [Line Save].
  destruct Move as (op & suf & args & E & Permit & Move). apply (f_equal (fun xs => hd (fetch half) xs)) in E.
  cbn [hd] in E. rewrite E in Line. assert (op = "mov"%string) by (injection E; auto). subst op.
  eapply routed_line; [exact Line|apply ordinary_here; discriminate|exact Permit|]. intro h. rewrite Move. exists cur. split; [apply rt_refl|]. rewrite Open.
  assert (Pm : pm = allocated_placement f (lowered x) rc).
  { unfold pm,lo,layout_of,f,rc. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
  pose proof (temp_member _ _ _ Temp) as Class.
  assert (M : In (d,k) (pm_temps pm)) by (rewrite Pm; exact Class).
  assert (Only : forall r, In (d,r) (pm_temps pm) -> r = k).
  { rewrite Pm. intros r T. exact (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ Valid At) T Class). }
  destruct (replace_cell (after_poll st t) (pm_home pm d) (integer_cell k z)) as (out & Other & Cell).
  set (last := cursor f out locals cs b rest j next fuel).
  assert (Short : local_path ge lo [] cur last).
  { eapply rt_trans; [|exact (local_locations ge lo [] f out locals cs b trail rest j next fuel Trail)].
    eapply scalar_local with (d:=d) (k:=k); [|reflexivity|exact Regions|reflexivity|exact Only|destruct Kind as [->|[->| ->]]; discriminate].
    refine (SelectCursorStep.advanced md ge f st locals cs b d q k _ j m fuel p Word t out _ _ Get _). split.
    - intros y r T Write. rewrite lookup_put_name in *. destruct (name_eqb y d) eqn:Test.
      + apply name_eqb_true in Test. subst y. rewrite (Only r T). change (read_temp pm out d k = Some (WInt z)).
        destruct Kind as [->|[->| ->]]; unfold read_temp; now rewrite Cell.
      + apply name_eqb_false in Test. destruct Write as [[->|[]]|Changed]; congruence.
    - intros home FreeCell. apply Other. intro Alias. exact (FreeCell d k M (or_introl (or_introl eq_refl)) (or_introl Alias)). }
  assert (Local : local_path ge lo [] l last).
  { eapply rt_trans; [exact (local_locations ge lo [] f st locals cs b lead seq j m fuel Lead)|exact Short]. }
  destruct (carry_path_member _ _ _ _ _ _ Valid Plain Reads Env Fn Path Local) as (_ & _ & Carry).
  destruct (RootPush.reached_ready _ _ _ _ Valid Plain Reads Env Fn Path) as [_ [defs R]].
  pose proof (SelectForwardKeep.past_helper f defs b lead (Let d k VaArg [Tmp q]) trail rest j R ltac:(destruct k; discriminate) Trail) as Empty.
  assert (Roots : resident w md c last t).
  { exists K,ro,arrays. split; [destruct Heap; now constructor|]. split; [apply empty_locals; exact Objects|].
    split; [|exact (conj Wait (conj Scanned Free))]. apply at_cut; [exact Empty|].
    intros y ptr T Need Not Read e Low. destruct (Carry y Need T Not e Low) as [Prior Old].
    rewrite Old in Read. exact (Live y ptr T Prior Not Read e Low). }
  destruct (here _ _ _ _ _ _ _ _ Frame) as (pl & r & P0 & C0 & Body).
  change (Abi.lower_function (Abi.module_symbols md) (fn x) = Some pl) in P0. rewrite Plan in P0. injection P0 as <-.
  change (allocated_context (Abi.module_symbols md) (fn x) (lowered x) = Some r) in C0. rewrite Ctx in C0. injection C0 as <-.
  pose proof (body_frame _ _ _ _ _ Body) as Before. pose proof (preserve_body _ _ _ _ _ _ Same Body) as Current.
  destruct Same as (Bytes & Pages & Same). assert (BP : get_reg S64 RBP u = get_reg S64 RBP t) by (apply Same; [now left|discriminate]).
  assert (Enc : encodes (out (pm_home pm d)) (wrap S64 z)).
  { rewrite Cell. apply integer_write. unfold z,half. destruct Kind as [->|[->| ->]]; apply wrap_small,read_at_range. }
  assert (Small : wrap (width half) z = z) by (apply wrap_small,read_at_range).
  assert (Dest : integer_destination pm rc phys s m t d).
  { refine (load_destination _ x pm phys s m t d Ctx Pm Kept Place _). intros e Home.
    apply slot_accessible; [exact Bounds| |exact (proj1 Before)].
    eapply (slots _ _ _ _ _ _ _ _ Frame _ _ d k e Plan Ctx); [rewrite Pm in M; exact M|left; rewrite Pm in Home; now symmetry]. }
  pose proof (local_run _ _ _ _ _ Short) as Reach.
  pose proof (local_prefix _ _ [d] _ _ Local) as PathD.
  unfold integer_destination in Dest. unfold rstore_key in Save. destruct (nm_find d (rc_reg rc)) as [r|] eqn:Dst.
  - destruct Dest as [Home Saved]. rewrite Home in Other,Enc. rewrite Wide in Save.
    set (v := set_reg S64 (home_register r) z u).
    assert (Store : moves a phys lo cur u [ins "mov" (class_suffix half) [reg (if half then "eax" else "rax");reg (hreg_at r half)]] v).
    { eapply decoded_move with (i:=IMov (width half) (SReg RAX) (home_register r)); [auto|destruct half,r; reflexivity|intros; discriminate|].
      intro tick. cbn [Amd64Step.step source_value]. unfold v. rewrite <- Small, <- zero_upper.
      unfold get_reg in Reg |- *. rewrite <- Reg,wrap_narrower by (destruct half; cbn; lia). reflexivity. }
    destruct Store as (o & sf & args' & Code & Safe & Effect). injection Code as <- <- <-.
    eapply routed_line; [exact (proj1 (placed_cons _ _ _ _ Save))|apply ordinary_here; discriminate|exact Safe|]. intro tick. rewrite Effect. exists last. split; [exact Reach|].
    apply (Exit out v PathD (SaveAnchor v ltac:(intros y _; exact (f_equal (fun b => b y) Bytes)))).
    + eapply BufferedLane.keep_private; [exact Ready|exact Frame| |reflexivity|exact Pages|reflexivity|intros y _; unfold v; cbn [set_reg bytes]; now rewrite Bytes].
      exists (lowered x),rc. split; [exact Plan|]. split; [exact Ctx|]. exact (register_write pm rc s _ u out r z Current Other Enc Saved).
    + unfold FixedSender.backed,v. cbn [set_reg mapped]. now rewrite Pages.
    + eapply RootRecovery.register_roots; [exact Preserve|exact Roots|intros; discriminate|exact Bytes|exact Pages|].
      unfold v. rewrite get_set_reg_other; [exact BP|destruct r; discriminate].
  - destruct Dest as (e & Slot & Home & [_ Good] & _). rewrite Home in Other,Enc,Cell.
    unfold slot_store,with_slot in Save. rewrite Slot in Save.
    destruct (save_slot a phys lo cur s Bounds rc u e "rax" RAX eq_refl
      (slot_still _ _ _ _ _ Pages Good) (eq_trans BP (proj1 Before))) as (o & sf & args' & Code & Safe & Effect).
    injection Code as <- <- <-. eapply routed_line; [exact (proj1 (placed_cons _ _ _ _ Save))|apply ordinary_here; discriminate|exact Safe|].
    intro tick. rewrite Effect,Reg. exists last. split; [exact Reach|].
    set (v := set_bytes (write_at S64 (bytes u) (at_slot s e) z) u).
    assert (Private : local_bytes s t v).
    { intros y Away. unfold v. cbn [set_bytes bytes]. rewrite Bytes. exact (private_slot _ _ _ _ z Good Before y Away). }
    assert (New : active_frame w md os a inner s last v).
    { eapply BufferedLane.keep_private; [exact Ready|exact Frame| |reflexivity|exact Pages|reflexivity|exact Private].
      exists (lowered x),rc. split; [exact Plan|]. split; [exact Ctx|].
      exact (spill pm rc _ _ u out e z Current Other Enc (slot_range _ _ _ _ Good) (slot_align _ _ _ _ Good) (slot_clear _ _ _ _ Good)). }
    apply (Exit out v PathD (SaveAnchor v Private) New); [unfold FixedSender.backed,v; cbn [mapped set_bytes]; now rewrite Pages|].
    assert (Control' : frame_ready last) by (destruct Control as (_ & Ls & Neg & _); split; [reflexivity|split; [exact Ls|split; [exact Neg|intros; discriminate]]]).
    eapply (fun A B C D E F G H I J K0 L M N O P Q R S => proj1 (BufferedMoves.adapter_scalar_roots w md os a ge c inner last t s (lowered x) rc t e v z A B C D E F G H I J K0 L M N O P Q R S)) ; [intros Ne; exact (False_rect _ (Ne Objects))|exact Ready|exact Control'|exact Empty|exact Roots|exact Plan|exact Ctx|exact New|exact Before|exact Good| |
      reflexivity|exact Pages|reflexivity| |exact (SelectRuntime.linked_origins _ _ Honest)|exact (conj Valid (conj Plain (conj Reads Env)))|exact At|exists d,k; auto].
    + intro cap. change (out (HSlot e) <> CCap cap). rewrite Cell. destruct Kind as [->|[->| ->]]; discriminate.
    + unfold v. cbn [set_bytes bytes]. now rewrite Bytes.
Qed.
End File.
