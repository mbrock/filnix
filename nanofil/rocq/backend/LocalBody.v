(** A variadic function must see the same arguments in both runs.
    We use the address that the runtime returns for the IR's copy of
    the arguments. We then follow both runs into the function. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import SelectRouting Asm Plan Layout Regs EmitObject Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64AuditCompiler Amd64AuditInterface Amd64StaticUsesLines Amd64AuditWorld Amd64File Amd64Procedure
  Amd64ProcedureLoop Amd64LoopGuard Amd64Labels Located LocatedAllocation Gimso SelectRep SelectStack
  SelectDriver SelectCall SelectPacket SelectFile SelectRoutes SelectRetained SelectHomes SelectImportLane SelectReturn
  SelectMap SelectLayout SelectWindows SelectInv SelectRuntime SelectPromotion SelectPromotionRoots
  SelectVariadicSave SelectImportFrame SelectSnapshotLayout SelectSnapshotStage SelectSnapshotLines SelectVariadicStep.
From Backend Require SelectCallee SelectFastTarget LocatedReplay SelectResult SelectSuspended SelectGenericSend SelectVariadicRoute
  SelectSnapshotEnter SelectNamedEntry SelectNamedFrame SelectSnapshotLive
  SelectGenericWords SelectSnapshotFrame SelectAdapterFrame SelectSnapshotPredict
  SelectMapActive SelectCollect SelectTrace SelectAuxOrigin SelectReserved SelectAuxRow.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

From Stdlib Require Import Relations.
From Backend Require LocalCollect LocalPromotion LocalOlder LocalPacketEnter LocalFrame LocalLive LocalLanding
  BufferedBase BufferedSaved BufferedInvoke BufferedOrigin BufferedPins BufferedArrivalSpace FixedSender BufferEntry
  OpenLocated Ledger History PacketTransfer RootSegment.
Lemma packet c public R u i args xs : tls (call_machine c) = tls (call_machine public) ->
  SelectGenericSend.packet_at c R u i args xs -> SelectGenericSend.packet_at public R u i args xs.
Proof.
  intro T. revert i xs. induction args as [|[k x] args IH]; intros i [|z xs]; cbn; auto.
  unfold SelectGenericSend.cell_at. rewrite T. intros [A B]. split; [exact A|now apply IH].
Qed.
From Backend Require Import SelectFootprint.
Section CallerMode.
Context {how : BufferedOrigin.binding} (public : function_call).
(** The caller needs to know where the arguments went. We give it
    the address the runtime chose when it copied them. *)
Theorem invoke_to {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md os {rt}
    (a : addresses rt (output_lines os)) (mode : routing a) ge c pc u K ro arrays f st locals label tail j cs m fuel d pt pd args g xs ys first bs
    rc parent before R raw pl im generic need ws res body x entry ls :
  let code := output_lines os in let s := call_machine c in let sy := Abi.module_symbols md in let lo := layout_of md in
  let r := binding_of rc d in
  let l := mkLConfig (mkLFrame f st locals None pt) cs m fuel in let lf := mkLFrame f st locals None (Exec label tail j) in
  let callers := (lf,pd)::cs in let links := frame_link rc parent::ls in
  let k := List.length (Abi.fast_params (fn_params g)) in let n := List.length (fn_params g) in
  let target := start os x in let cut := cuts os md in
  let program := SelectVariadicRoute.rest generic need ws res in
  let rel := rep os md (BufferedInvoke.indexed (how:=how) w md os a ge c OutsideStep mode) in
  let outer := call_machine public in
  balance w true public lf cs m -> saved_locals md c lf cs -> local_target g (context x) = true ->
  program_ok md ge -> BufferedOrigin.buffered public = true -> FixedSender.ready w md public how ->
  honest w rt -> compiles_to_amd64 md code -> returns_outside a public /\ BufferedBase.support w md os a mode public ->
  (exists i, label_pc code (call_label public) = Some i) -> reached md ge public l -> LocatedReplay.replay md ge public l -> fuel < 0 ->
  OpenLocated.open_reached OutsideStep md ge public l -> Ledger.account w (call_memory public) m ->
  BufferedBase.anchor w md os a how public c before -> private_change s before u ->
  backed c before -> active_frame w md os a c parent l before -> rc_framed rc = true -> frame_link rc parent <> 0 ->
  frame_link rc parent <> tls parent+16 -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  suspended md s cs parent before ls rc entry entry -> stack u <= stack entry ->
  chain md s callers entry entry links -> Forall2 (SelectSuspended.caller md rt entry) callers links ->
  waiting_all w md K m ro entry callers links -> retained_on w md public l entry K ro arrays ->
  FixedSender.backed public u -> retained_on w md public l u K ro arrays -> lock_state w (bytes u) (tls outer) = released ->
  top_link s u = top_link entry entry -> limit u = limit s -> helper_prefix public u ->
  callers_linked w s u u -> mapped_slots w outer K m u ->
  (forall p, stack entry <= p < stack s+8 -> bytes u p = bytes entry p) ->
  tls u = tls s -> get_reg S64 RBX u = tls s -> get_reg S64 RSI u = 8 * Z.of_nat (List.length args) ->
  SelectGenericSend.packet_at c (home_lower w K m ro u) u 0 args xs -> (List.length args <= 32)%nat ->
  reaches mode public pc u -> nth_error code pc = Some SelectVariadicRoute.helper ->
  limit s - 1072 <= stack u -> 504 <= stack u <= stack s-24 -> stack u mod 16 = 0 ->
  limit s - stack_slack + 16 + pop k + depth (context x) <= stack u ->
  packed rc parent before (view (lo_place lo f) st) R args xs raw ->
  ((map fst (fn_params g) = firstn n (map arg_class args) /\ ys = firstn n xs) \/
   (Forall (fun p => In (fst p) [W;L;P]) (fn_params g) /\ SelectGenericWords.convert (fn_params g) args xs = Some ys)) ->
  (n <= List.length xs)%nat -> (n <= 32)%nat -> (k <= 64)%nat ->
  fn_blocks g = first::bs -> (local_objects g <> [] -> SelectRuntime.nested md) -> variadic_func g = true ->
  (forall b init, (xs <> [] -> b + req_extent (packet_request xs) <= 2^48) ->
    forallb snapshot_word xs = true -> (xs <> [] -> fresh m (packet_request xs) b) ->
    loaded (lo_place lo g) (put va_snapshot (SelectVariadicStep.hidden m xs b) (bindings g ys)) init ->
    let next := mkLConfig (mkLFrame g init (SelectLocalStart.pending g) None (Enter (b_label first) None)) callers (promoted m xs b) fuel in
    lreachable ge lo l next /\ LocatedReplay.replay md ge public next) ->
  (forall x k, In (k,x) (fn_params (private_body g)) -> In (P,x) (fn_params (private_body g)) -> k = P) ->
  In x (items md) -> fn x = g -> action x = Entry -> SelectLayout.listing os (index x) g (lowered x) (context x) ->
  body_image g (lowered x) (context x) = Some im ->
  Abi.lower_function sy g = Some (lowered x) -> allocated_context sy g (lowered x) = Some (context x) ->
  parameters im (allocated_placement g (lowered x) (context x)) (body_sources g) (incoming_registers (lowered x)) = true ->
  Abi.public_object g = Some (GenericOnly need ws res) -> In (fn_ret g) [RVoid;RClass W;RClass L;RClass P] ->
  linked_word rt (generic ++ ".body") 0 = Some body -> body_read rt code body 8 Read ->
  (forall v m, represents_memory w v m -> accessible S64 body v = true /\ read_at S64 (bytes v) body = address_of a target) ->
  (forall state, line_at a (SelectRuntime.word_at state (get_reg S64 RSI state)) = Some target -> stays mode SelectFastCall.indirect_line state) ->
  (target < List.length code)%nat -> unique_labels code = true -> placed_at code (S pc) program ->
  (forall i, (S pc <= i < S pc + List.length program)%nat -> cut i = false) ->
  (let window := fun (W : machine -> nat -> Prop) => forall t last, line_at a (caller_pc t) = Some last ->
    placed_at code last (finish generic res (pop k)) ->
    (forall i, (last <= i < last + List.length (finish generic res (pop k)))%nat -> cut i = false) ->
    W t last in
   (exists dest mid outgoing alloc resume, d = General dest /\ pd = mkPending r None /\ fn_ret g = SelectResult.result_type rc dest /\
    (forall m fuel, saved_continuation md os a entry outgoing lf cs m fuel rc d resume) /\
    stack entry + 8 + outgoing = stack before /\ stack mid + 32 + alloc = stack entry /\
    0 <= outgoing /\ 0 <= alloc /\ outgoing + alloc + 64 <= 1072 /\
    thunk_saves entry mid /\ protected mid u /\ get_reg S64 RBX mid = tls s /\
    window (fun t _ => thunk_window md os a rc dest g mid t (pop k))) \/
   (pd = SelectAdapterFrame.converted_pending r (fn_ret g) /\
    dynamic_home (lo_place lo f) rc d /\ stack entry + 8 = stack before /\ protected entry u /\
    window (fun t last => read_at S64 (bytes t) (stack t + pop k + 32) = caller_pc entry ->
      SelectAdapterFrame.promoted_window md os a lf cs rc r g t last (pop k)))) ->
  run_by mode BufferEntry.owned result ge lo cut rel public false l pc u.
Proof.
  intros code s sy lo r l lf callers links k n target cut program rel outer Reserve SavedLocal BudgetOK Program Test Facts Honest Built External Origin Reach Replay Neg
    Actual Account Anchor Private Back State Framed NZ Apart Plan Ctx Susp Below Chain Parents Wait Old
    Map Heap Lock Head Limit Prefix Linked Slots Same TLS BX Length Packet Count Path Line Low Range Align Depth
    Pack Types Enough Small Fit Blocks Locals Var Receipt Unique Member F EntryAt Listed Image Lower CtxG Inputs
    Object Ret Link Own Read LocalTarget Bound Labels HerePC Open Route.
  destruct (here _ _ _ _ _ _ _ _ State) as (p & q & P & Q & Body).
  change (Abi.lower_function sy f = Some p) in P. rewrite Plan in P. injection P as <-.
  change (allocated_context sy f pl = Some q) in Q. rewrite Ctx in Q. injection Q as <-.
  assert (Floor : limit s - stack_slack <= stack u - 512) by (unfold stack_slack; lia).
  set (J := scanned w K u (saved_origin u) m).
  set (PacketKeep := small w K u m xs).
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ Test Facts Anchor) as Ready.
  pose proof (BufferedBase.public _ _ _ _ Ready) as Public.
  destruct (BufferedBase.private_root _ _ _ _ Ready) as (Less & _ & T & Lim & _). fold s outer in Less,T,Lim.
  pose proof Program as (Valid & Plain & Reads & Env).
  pose proof (metadata_at _ _ _ _ _ _ _ _ Old) as OldMeta.
  assert (TopU : top_link outer u = top_link entry entry) by (unfold top_link in *; now rewrite <- T).
  destruct (LocalCollect.collect w md rt public c l entry u K ro arrays callers _ _ xs Valid Plain Reads Ready Honest Map Old Heap Prefix Slots
    (eq_trans TLS T) TopU Chain Parents Wait ltac:(fold outer;lia) Same) as (Traced & Reduced & ScanU & WaitJ).
  assert (Cut : cut target = true) by (apply (cut_member os md x); [exact Member|now left]).
  refine (LocalPromotion.call w md a mode ge lo cut rel public l pc u args xs K ro arrays Public Honest Built External Path Line
    ltac:(fold outer;lia) Align (eq_trans TLS T) Length Count (packet _ _ _ _ _ _ _ T Packet) Reduced Prefix (proj1 (proj2 Replay)) _).
  intros v more flags arr b mem Space Loan Call Pair Words Fresh Extent Empty Root Ext Prior Held At.
  assert (Stack : stack v = stack u) by (apply (registers_kept _ _ _ _ (proj1 Call)); cbn; intuition discriminate).
  assert (BackV : FixedSender.backed public v).
  { intros p L. rewrite <- (Map p L). unfold BufferedOrigin.lent in L. rewrite Test in L. exact (proj1 Loan p L). }
  assert (Sub : forall d, J d -> PacketKeep d) by (intros id0 [D Trace]; split; [exact D|now left]).
  assert (TraceExt : extends J m ro more mem flags).
  { split; [intros; apply (proj1 Ext),Sub; assumption|]. split.
    - intros tag i [D Trace]. apply (proj1 (proj2 Ext)). split; [exact D|now left].
    - intros i obj RowF [A|D]; apply (proj2 (proj2 Ext) _ _ RowF); [left; now apply Sub|now right]. }
  destruct (LocalOlder.older public w md c l u v J ro arrays more mem flags Ready (eq_trans TLS T) Prefix Linked Traced ScanU Lock Loan Call TraceExt)
    as (Links & Scan & Top & Free). fold outer in Top,Free.
  rewrite <- T in Free. unfold top_link in Top. rewrite <- T in Top.
  assert (Dest : line_at a (address_of a target) = Some target).
  { pose proof (SelectCallee.public_target _ _ _ _ _ Listed Labels) as Label.
    unfold target,start in *. rewrite EntryAt,F in Bound |- *.
    exact (enters_at _ _ _ _ _ Label Bound (SelectFastTarget.listed_entry _ _ _ _ _ _ Listed Label)). }
  refine (LocalPacketEnter.enter public w md a mode ge cut rel c (S pc) v more flags arr l callers m fuel (view (lo_place lo f) st) args g xs ys first b
    rc parent before R raw (lowered x) (context x) im generic need ws res body target (fun init => Receipt b init Extent Words Fresh) Ready BackV Held Fresh Empty Root
    eq_refl Pair Words ltac:(fold s; lia) ltac:(fold s; lia) Pack Types Enough Small Fit Var Unique Lower CtxG Inputs
    Object Ret Link Own _ LocalTarget Cut Labels HerePC Open _).
  { intros h History. destruct (Read h _ History) as [Access Word]. split; [exact Access|now rewrite Word]. }
  intros y last final arrays' zs h inner t init next Steps Past Grow Handles Previous New Typed Load Receive SP Pages Outside Keep Len Bank Last End Clear.
  destruct (LocalFrame.pushed public w md c u v y body (address_of a last) k h _ zs Ready Map Loan Call TLS Limit BX Fit
    ltac:(fold s; lia) ltac:(fold s; lia) SP Pages Outside Keep Len Bank)
    as (LowY & Pos & Thread & Limit' & Head' & RBXt & High & SavedBytes & Mapped & Change & Above).
  change (stack t + 8 + pop k = stack u) in Pos. change (limit t = limit s) in Limit'.
  pose proof (pop_size k Fit) as Drop.
  destruct (Receive Change ltac:(lia) ltac:(fold s k; lia)) as (Args & Incoming & Borrow & Index).
  assert (Return : line_at a (caller_pc t) = Some last).
  { assert (SavedWord : caller_pc t = address_of a last) by exact (saved_address a _ _ (proj1 (Amd64File.located _ _ a _ _ Last))).
    now rewrite SavedWord. }
  assert (Aligned : stack t mod 16 = 8).
  { replace (stack t) with (stack u - 8 - pop k) by lia.
    rewrite Zminus_mod,(Zminus_mod (stack u) 8),Align,(proj2 Drop). reflexivity. }
  assert (Frames : chain md s callers t t links /\
    (forall p, stack entry <= p < stack s+8 -> bytes t p = bytes entry p) /\
    (stack s+8 <= tls t \/ tls t+24 <= stack t -> returns_to w md os a c t g callers)).
  { destruct Route as [(dest & mid & outgoing & alloc & resume & -> & Pending & ResultType & Saved & Send & Adapter & Out & Size & Room & Saves & Protect & Reg & Window)|
      (Pending & Home & Send & Protect & Window)].
    - destruct (LocalFrame.frame public w md c parent before cs lf pd ls pl rc entry mid u v y body (address_of a last) k h _ zs outgoing alloc
        Ready Map Loan Call TLS Limit BX Fit ltac:(fold s; lia) ltac:(fold s; lia) Align SP Pages Outside Keep Len Bank Susp Send Adapter
        Out Size Room Saves Protect Reg Head Top Same Plan Ctx Body Framed NZ Apart)
        as (LinkFrame & Child & _ & _ & _ & _ & Older & _).
      split; [exact Child|]. split; [exact Older|]. intro Away. right. right. left.
      exists inner,rc,dest,resume,parent,before,ls,entry,mid,outgoing,alloc,(pop k).
      split; [reflexivity|]. split; [exact Borrow|]. split; [exact Away|]. split; [exact Pending|].
      split; [exact ResultType|]. split; [exact Var|]. split; [exact Saved|]. split; [exact LinkFrame|].
      split; [exact (Window t last Return End Clear)|]. split; [exact Framed|]. split; [exact NZ|].
      split; [exact Back|]. split; [reflexivity|]. split; [exact SavedLocal|]. intros. destruct State. constructor; assumption.
    - destruct (SelectNamedFrame.promoted_chain md s cs parent before ls rc entry u (SelectSnapshotPredict.prepared y body)
        (address_of a last) (pop k) lf pd pl Susp Send Protect LowY Pos ltac:(lia) (proj2 Drop) Thread Limit'
        (eq_trans Head' (eq_trans Top Head)) RBXt High (fun p P => proj1 (SavedBytes p P)) Plan Ctx Body Framed NZ Apart)
        as ((Restore & Size & Height & BX' & OldBX & R13' & R12') & Child & Older).
      split; [exact Child|]. split; [exact Older|]. intro Away. right. right. right. left.
      exists inner,rc,d,last,parent,before,ls. split; [reflexivity|]. split; [exact Borrow|]. split; [exact Away|].
      split; [exact Var|]. split; [exact Pending|]. split; [now exists pl|]. split; [exact Home|].
      split.
      { apply (Window t last Return End Clear). pose proof (proj1 Protect).
        replace (stack t + pop k + 32) with (stack entry) by lia.
        pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)). apply read_at_agree.
        intros i I. change (0 <= i < 8) in I. apply Older. lia. }
      split; [exact Restore|]. split; [exact Size|].
      split; [exact (proj2 Drop)|]. split; [change (stack t + pop k + 40 = stack before); pose proof (proj1 Protect); lia|].
      split; [exact BX'|]. split; [exact R13'|].
      split.
      { change (read_at S64 (bytes t) (stack t + pop k + 16) = get_reg S64 R12 before).
        replace (stack t + pop k + 16) with (stack t + pop k + 8 + 8) by lia. exact R12'. }
      split.
      { change (read_at S64 (bytes t) (stack t + pop k + 24) = get_reg S64 RBX before).
        replace (stack t + pop k + 24) with (stack t + pop k + 16 + 8) by lia. exact OldBX. }
      split; [exact Framed|]. split; [exact NZ|]. split; [exact Back|]. split; [reflexivity|].
      split; [exact SavedLocal|]. split; [discriminate|]. intros. destruct State. constructor; assumption. }
  destruct Frames as (Child & Older & Resume).
  assert (NoNew : forall i e, object_region i (m_regions m) = Some (mkRegion i e Memory.Stack Live) -> final i -> PacketKeep i).
  { intros i e Found InFinal. apply (Prior i e Found). apply (Previous i e); [|exact InFinal].
    unfold mem. destruct xs; [exact Found|]. unfold promoted. rewrite Identity.snapshot_values_regions,(lookup_old _ _ _ _ _ Found). reflexivity. }
  destruct (LocalLive.live w md rt public c l entry u v t callers links g first bs init fuel mem PacketKeep ro more flags arrays' final
    Ready ltac:(discriminate) Blocks Chain Parents WaitJ OldMeta Child Older Ext Grow Handles (SelectReserved.promote_rows _ _ _ _ Fresh) NoNew New Incoming TLS ltac:(fold s; lia) Top Head' Links Scan Free Mapped Change Above)
    as (Roots & Stack' & All).
  assert (BackT : FixedSender.backed public t) by (intros p L; change (mapped t = mapped v) in Mapped; rewrite Mapped; now apply BackV).
  assert (Paid : SelectLocalState.entry_credit w md c t g callers).
  { refine (SelectRest.credit_at_call w md c parent lf cs t g pd pl rc (paid _ _ _ _ _ _ _ _ State) Plan Ctx _ _ _).
    - pose proof (proj1 (proj2 (body_frame _ _ _ _ _ Body))) as SP0. unfold at_slot in SP0.
      destruct Route as [(dest & mid & outgoing & alloc & resume & _ & _ & _ & _ & Send & Adapter & Out & Size & _ & _ & Protect & _)|(_ & _ & Send & Protect & _)];
        pose proof (proj1 Protect); lia.
    - rewrite Limit'. exact (eq_sym (proj1 (proj2 (chain_bounds _ _ _ _ _ _ (proj1 Susp))))).
    - intros gp gc A C. fold sy in A,C. rewrite Lower in A. injection A as <-. rewrite CtxG in C. injection C as <-. exact BudgetOK. }
  assert (NextReach : reached md ge public next).
  { destruct Reach as (ticks & initial & start & Negative & First & Run). exists ticks,initial,start.
    split; [exact Negative|]. split; [exact First|exact (append_core _ _ _ _ _ Run Steps)]. }
  assert (Credit : balance w true public (lc_frame next) callers mem).
  { apply SelectReserved.extend. refine (SelectReserved.promote_spare _ _ _ _ _ _ _ Reserve Fresh Space).
    exact (SelectReserved.waiting_rows _ _ _ _ _ _ _ _ _ _ _ Chain Wait
      (BufferedArrivalSpace.older_names _ _ _ _ Valid Plain Reads Env (BufferedBase.member _ _ _ Public) NextReach)). }
  assert (Bill : History.paid w m mem).
  { split.
    - intros id obj F0. unfold mem. destruct xs; [now left|]. unfold promoted.
      rewrite Identity.snapshot_values_regions. exact (Identity.allocated_persists _ _ _ _ _ F0).
    - intros origin ls0 Rows Bank0. exact (SelectReserved.promote_spare _ _ _ _ _ _ Rows Bank0 Fresh Space). }
  assert (Writes : clos_refl_trans _ (BufferedSaved.write w md public c) before t).
  { eapply rt_trans with (y:=u); [apply rt_step,BufferedSaved.spill;exact Private|].
    eapply rt_trans with (y:=v); [apply rt_step; eapply BufferedSaved.helper; [exact Loan|]|apply rt_step,BufferedSaved.spill;exact Change].
    intros z Z. unfold BufferedSaved.window in Z. change (stack u + 0 <= z /\ True /\ True). fold s in Z. auto with zarith. }
  rewrite Cut. apply RootSegment.local_leaf.
  pose proof (proj1 (BufferedBase.limits _ _ _ Public)) as LowStack. fold outer in LowStack.
  exact (LocalLanding.enter w md os a mode ge c f st locals label tail j cs m fuel pt parent rc pd ls
    generic g first bs _ mem y body (address_of a last) im x public before Paid Credit Program Test Facts External Origin Reach Actual Account Bill Anchor Writes Steps Past Neg
    Var Blocks Locals Resume Member F EntryAt Listed Image Typed Load Args Borrow Index
    ltac:(change (limit t - stack_slack + 8 <= stack t); lia) Aligned
    ltac:(change (depth (context x) + 8 <= stack t); lia) BackT Child Stack' All Roots).
Qed.
End CallerMode.
