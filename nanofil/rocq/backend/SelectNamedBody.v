(** A variadic function must see the same arguments in both runs.
    We use the address that the runtime returns for the IR's copy of
    the arguments. We then follow both runs into the function. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import SelectFootprint SelectRouting Asm Plan Layout Regs EmitObject Amd64Word Amd64Memory Amd64Machine Amd64Step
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

Section CallerMode.
Context {allow_locals : bool}.

(** The caller can record the argument copy once it knows the address
    is fresh and the copy leaves room for later stack allocations. *)
Definition records w m c (before after : function_call -> lconfig -> nat -> machine -> Prop) :=
  forall xs b, (xs <> [] -> fresh m (packet_request xs) b) ->
    (stable w -> forall p n, fst (local_space w) <= p -> SelectLocalSpace.room (p,snd (local_space w)) m n ->
      SelectLocalSpace.room (p,snd (local_space w)) (promoted m xs b) n) ->
    forall l pc u, lc_mem l = promoted m xs b -> before c l pc u -> after c l pc u.

(** The caller needs to know where the arguments went. We give it
    the address the runtime chose when it copied them. *)
Theorem invoke_to {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md os {rt}
    (a : addresses rt (output_lines os)) (mode : routing a) ge c pc u K ro arrays f st locals label tail j cs m fuel d pt pd args g xs ys first bs
    rc parent before R raw pl im generic need ws res body x entry ls rel :
  let code := output_lines os in let s := call_machine c in let sy := Abi.module_symbols md in let lo := layout_of md in
  let r := binding_of rc d in
  let l := mkLConfig (mkLFrame f st locals None pt) cs m fuel in let lf := mkLFrame f st locals None (Exec label tail j) in
  let callers := (lf,pd)::cs in let links := frame_link rc parent::ls in
  let k := List.length (Abi.fast_params (fn_params g)) in let n := List.length (fn_params g) in
  let target := start os x in let cut := cuts os md in
  let program := SelectVariadicRoute.rest generic need ws res in
  records w m c (rep os md (inv_by w md os a ge allow_locals mode)) rel ->
  balance w allow_locals c lf cs m -> saved_locals md c lf cs -> (allow_locals = false -> local_objects f = []) -> local_target g (context x) = true ->
  program_ok md ge -> ready w md c -> honest w rt -> compiles_to_amd64 md code -> returns_outside a c /\ services mode w md c ->
  (exists i, label_pc code (call_label c) = Some i) -> reached md ge c l -> LocatedReplay.replay md ge c l -> fuel < 0 ->
  backed c before -> active_frame w md os a c parent l before -> rc_framed rc = true -> frame_link rc parent <> 0 ->
  frame_link rc parent <> tls parent+16 -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  suspended md s cs parent before ls rc entry entry -> stack u <= stack entry ->
  chain md s callers entry entry links -> Forall2 (SelectSuspended.caller md rt entry) callers links ->
  waiting_all w md K m ro entry callers links -> retained_on w md c l entry K ro arrays ->
  backed c u -> retained_on w md c l u K ro arrays -> lock_state w (bytes u) (tls s) = released ->
  top_link s u = top_link entry entry -> limit u = limit s -> helper_prefix c u ->
  callers_linked w s u u -> mapped_slots w s K m u ->
  (forall p, stack entry <= p < stack s+8 -> bytes u p = bytes entry p) ->
  tls u = tls s -> get_reg S64 RBX u = tls s -> get_reg S64 RSI u = 8 * Z.of_nat (List.length args) ->
  SelectGenericSend.packet_at c (home_lower w K m ro u) u 0 args xs -> (List.length args <= 32)%nat ->
  reaches mode c pc u -> nth_error code pc = Some SelectVariadicRoute.helper ->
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
    lreachable ge lo l next /\ LocatedReplay.replay md ge c next) ->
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
  run_by mode FileCall.owned result ge lo cut rel c false l pc u.
Proof.
  intros code s sy lo r l lf callers links k n target cut program RecordAt Reserve SavedLocal Objects BudgetOK Program Ready Honest Built External Origin Reach Replay Neg
    Back State Framed NZ Apart Plan Ctx Susp Below Chain Parents Wait Old
    Map Heap Lock Head Limit Prefix Linked Slots Same TLS BX Length Packet Count Path Line Low Range Align Depth
    Pack Types Enough Small Fit Blocks Locals Var Receipt Unique Member F EntryAt Listed Image Lower CtxG Inputs
    Object Ret Link Own Read LocalTarget Bound Labels HerePC Open Route.
  destruct (here _ _ _ _ _ _ _ _ State) as (p & q & P & Q & Body).
  change (Abi.lower_function sy f = Some p) in P. rewrite Plan in P. injection P as <-.
  change (allocated_context sy f pl = Some q) in Q. rewrite Ctx in Q. injection Q as <-.
  assert (Floor : limit s - stack_slack <= stack u - 512) by (unfold stack_slack; lia).
  set (J := scanned w K u (saved_origin u) m).
  assert (TopU : top u = top_link s u) by (change (top_link u u = top_link s u); unfold top_link; now rewrite TLS).
  assert (NZU : top u <> 0) by (rewrite TopU; exact (proj1 (proj2 Prefix))).
  assert (Seen : forall p cap, roots (registered_frame w) p cap -> word_at u p <> 0 ->
      traced_slot w u (saved_origin u) (word_at u p) \/ aux_target w u (saved_origin u) (word_at u p)).
  { destruct Prefix as (_ & _ & _ & nodes & L). eapply SelectCollect.numbered_trace;
      [exact Ready|exact Heap|exact NZU|rewrite TopU; exact L]. }
  assert (Pins : forall i, pins (registered_frame w) i -> traced w K u (saved_origin u) m i).
  { destruct Prefix as (_ & _ & _ & nodes & L). eapply pin_at_cut with (l:=l) (ls:=nodes);
      [exact Ready|exact Heap|exact NZU|rewrite TopU; exact L]. }
  assert (HPins : forall k i, handle_pins (registered_frame w) k i -> marked w K u (saved_origin u) m k i).
  { intros tag i P. destruct Prefix as (_ & _ & _ & nodes & L).
    destruct (initial_call _ _ _ Ready) as [[_ (spec & u0 & _ & _ & _ & _ &
      (_ & (B & _ & _ & _ & Roots & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Frozen & _) & _) & _)] _].
    destruct (outside_at _ _ _ _ _ _ _ _ Heap) as [Bytes _ _ Links _ _ Held].
    destruct (special_headers _ _ _ _ _ (retained_heap _ _ _ _ _ _ _ _ Heap) tag i (Held tag i P)) as [[RangeH _] _].
    destruct (proj1 (frozen_source _ _ _ _ _ (saved_origin u) _ i Roots (metadata_at _ _ _ _ _ _ _ _ Heap) Links Bytes
      (surviving_chain _ _ _ _ nodes Links NZU ltac:(rewrite TopU; exact L)) (proj1 (Frozen tag i P))) ltac:(lia)) as [Slot|Array]; [now left|right; now left]. }
  pose proof (proj1 (collecting _ _ _ _ _ _ _ _ _ Heap Seen Pins HPins)) as Traced.
  assert (Reduced : retained_on w md c l u (small w K u m xs) ro arrays).
  { refine (narrow_retained w md c l u K ro arrays (saved_origin u) (visible w K u m xs) (SelectRuntime.promoted w K u m xs) _
      (fun _ T => or_introl T) (fun _ _ T => or_introl T) Heap Seen Pins HPins).
    split.
    { intros owner obj location tag i SeenBy Ki Found Pos Cap.
      assert (Life : r_life obj = Memory.Live).
      { destruct (r_life obj) eqn:Life; [reflexivity|].
        pose proof (Amd64Checks.freed_end _ _ _ _ (headers_on _ _ _ _ _ (retained_heap _ _ _ _ _ _ _ _ Heap) _ _ Ki Found) Life).
        unfold Amd64Published.pointer_position in Pos. lia. }
      destruct SeenBy as [Trace|Carry]; [left; right; right|right; right]; exists owner,obj,location; auto 8. }
    intros owner obj location dest targetObj [Trace|Carry] Ki Found Pos Cap Target Life;
      [left; eapply through_shadow|right; eapply packet_edge]; eassumption. }
  pose proof (chain_above _ _ _ _ _ _ u Chain Same) as Here.
  pose proof (SelectSuspended.keep_callers _ _ _ _ _ _ _ u Chain Parents Same) as Now.
  assert (LowE : limit s - stack_slack + 8 <= stack entry) by lia.
  assert (OriginU : saved_origin u = word_at u (top u+8)) by (unfold saved_origin; now rewrite (proj2 (Z.eqb_neq _ _) NZU)).
  assert (TopE : top u = top_link entry entry) by congruence.
  pose proof Program as (Valid & Plain & Reads & _).
  assert (ScanU : mapped_slots w s J m u).
  { destruct Slots as (Outer & Words & Rows & Cover).
    pose proof (SelectMapActive.caller_shape _ _ _ _ _ _ _ _ Valid Ready (linked_origins _ _ Honest) Map
      (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ Heap)) Outer (metadata_at _ _ _ _ _ _ _ _ Heap) Here Now ltac:(fold s; lia)) as Shape.
    rewrite <- TopE,(proj2 (proj2 (chain_bounds _ _ _ _ _ _ Chain))) in Shape.
    rewrite <- TopU in Words,Rows,Cover. unfold mapped_slots,J. rewrite <- TopU,OriginU.
    split; [exact Outer|]. split; [exact (proj2 (scan_small _ _ _ _ _ _ _ (conj Shape Words)))|].
    split; [|exact Cover]. eapply SelectAuxOrigin.scan_aux; [|reflexivity|reflexivity|reflexivity|exact Shape|exact Rows].
    unfold stack. pose proof (get_reg_range S64 RSP s). lia. }
  pose proof (metadata_at _ _ _ _ _ _ _ _ Old) as OldMeta.
  assert (MetaU : metadata_kept w entry u).
  { intros z Z. destruct (OldMeta z Z), (metadata_at _ _ _ _ _ _ _ _ Heap z Z). split; congruence. }
  assert (SeenLinks : forall p, In p links -> linked_frame u (saved_origin u) p (word_at u (p+8))).
  { pose proof (chain_links _ _ _ _ _ _ Here) as L. rewrite <- TopE in L. unfold links in L |- *.
    destruct L as [Eq [Nonzero Tail]]. rewrite <- Eq in Tail |- *. intros q [<-|I].
    - rewrite <- OriginU. now constructor.
    - eapply SelectTrace.older; [exact (current _ _ _ NZU)|exact Tail|exact I]. }
  pose proof (waiting_change _ _ _ _ _ _ _ _ _ _ u m Chain Wait eq_refl (same_rows _ _) MetaU
    ltac:(intros; apply Same; lia)) as Original.
  set (PacketKeep := small w K u m xs).
  assert (WaitU : waiting_all w md PacketKeep m ro u callers links).
  { refine (SelectCollect.waiting_locals w md rt c l u (saved_origin u) K ro arrays callers entry links PacketKeep
      Valid Ready Honest Heap Here Now Original _ _ _ _ (fun _ X => proj1 X)).
    - refine (SelectCollect.waiting_slots w md rt c l u (saved_origin u) K ro arrays callers links Ready Honest Heap
        (waiting_all_temps _ _ _ _ _ _ _ _ Original) _).
      exact (SelectTrace.suspended_word _ _ _ _ _ _ _ _ (saved_origin u) Valid Plain Reads Ready Map Here Now LowE SeenLinks).
    - intros p InLinks. split; [now apply SeenLinks|].
      destruct Slots as (_ & _ & Rows). rewrite <- TopU in Rows. rewrite OriginU in SeenLinks.
      apply (proj1 (SelectAuxRow.mapped_rows _ _ _ _ _ _ _) Rows). now apply SeenLinks.
    - intros id0 [D Trace]. split; [exact D|now left].
    - intros tag i [D Trace]. split; [exact D|now left]. }
  assert (WaitJ : waiting_all w md PacketKeep m ro entry callers links).
  { eapply waiting_change; [exact Here|exact WaitU|reflexivity|apply same_rows| |intros; symmetry; apply Same; lia].
    intros z Z. destruct (MetaU z Z). split; congruence. }
  refine (SelectPromotion.call w md a mode ge lo cut rel c l pc u args xs K ro arrays Ready Honest Built External Path Line
    ltac:(fold s; lia) Align TLS Length Count Packet Reduced Prefix (proj1 (proj2 Replay)) _).
  intros v more flags arr b mem Space Loan Call Pair Words Fresh Extent Empty Root Ext Prior Held At.
  destruct (above _ _ _ _ _ Ready Map ltac:(fold s; lia) Loan Call) as (Stack & BackV & _).
  assert (Sub : forall d, J d -> PacketKeep d) by (intros id0 [D Trace]; split; [exact D|now left]).
  assert (TraceExt : extends J m ro more mem flags).
  { split; [intros; apply (proj1 Ext),Sub; assumption|]. split.
    - intros tag i [D Trace]. apply (proj1 (proj2 Ext)). split; [exact D|now left].
    - intros i obj RowF [T|D]; apply (proj2 (proj2 Ext) _ _ RowF); [left; now apply Sub|now right]. }
  destruct (older w md c l u v J ro arrays more mem flags Ready TLS Prefix Linked Traced ScanU Lock Loan Call TraceExt)
    as (Links & Scan & Top & Free). fold s in Links,Scan,Top,Free.
  assert (Dest : line_at a (address_of a target) = Some target).
  { pose proof (SelectCallee.public_target _ _ _ _ _ Listed Labels) as Label.
    unfold target,start in *. rewrite EntryAt,F in Bound |- *.
    exact (enters_at _ _ _ _ _ Label Bound (SelectFastTarget.listed_entry _ _ _ _ _ _ Listed Label)). }
  refine (SelectSnapshotEnter.enter w md a mode ge cut rel c (S pc) v more flags arr l callers m fuel (view (lo_place lo f) st) args g xs ys first b
    rc parent before R raw (lowered x) (context x) im generic need ws res body target (fun init => Receipt b init Extent Words Fresh) Ready BackV Held Fresh Empty Root
    eq_refl Pair Words ltac:(fold s; lia) ltac:(fold s; lia) Pack Types Enough Small Fit Var Unique Lower CtxG Inputs
    Object Ret Link Own _ LocalTarget Labels HerePC Open _).
  { intros h History. destruct (Read h _ History) as [Access Word]. split; [exact Access|now rewrite Word]. }
  intros y last final arrays' zs h inner t init next Steps Past Grow Handles Previous New Typed Load Receive SP Pages Outside Keep Len Bank Last End Clear.
  destruct (SelectSnapshotFrame.pushed w md c u v y body (address_of a last) k h _ zs Ready Map Loan Call TLS Limit BX Fit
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
    - destruct (SelectNamedFrame.frame w md c parent before cs lf pd ls pl rc entry mid u v y body (address_of a last) k h _ zs outgoing alloc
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
  destruct (SelectSnapshotLive.live w md rt c l entry u v t callers links g first bs init fuel mem PacketKeep ro more flags arrays' final
    Ready ltac:(discriminate) Blocks Chain Parents WaitJ OldMeta Child Older Ext Grow Handles (SelectReserved.promote_rows _ _ _ _ Fresh) NoNew New Incoming TLS ltac:(fold s; lia) Top Head' Links Scan Free Mapped Change Above)
    as (Roots & Stack' & All).
  assert (BackT : backed c t) by (intros p L; change (mapped t = mapped v) in Mapped; rewrite Mapped; now apply BackV).
  assert (Cut : cut target = true) by (apply (cut_member os md x); [exact Member|now left]).
  assert (LowStack : 0 <= limit s - stack_slack).
  { destruct (ready_at _ _ _ Ready) as [[_ (spec & world & _ & _ & _ & Init & (_ & _ & _ & LowStack & _) & _)] _].
    unfold s. now rewrite Init. }
  assert (Paid : SelectLocalState.entry_credit w md c t g callers).
  { refine (SelectRest.credit_at_call w md c parent lf cs t g pd pl rc (paid _ _ _ _ _ _ _ _ State) Plan Ctx _ _ _).
    - pose proof (proj1 (proj2 (body_frame _ _ _ _ _ Body))) as SP0. unfold at_slot in SP0.
      destruct Route as [(dest & mid & outgoing & alloc & resume & _ & _ & _ & _ & Send & Adapter & Out & Size & _ & _ & Protect & _)|(_ & _ & Send & Protect & _)];
        pose proof (proj1 Protect); lia.
    - rewrite Limit'. exact (eq_sym (proj1 (proj2 (chain_bounds _ _ _ _ _ _ (proj1 Susp))))).
    - intros gp gc A C. fold sy in A,C. rewrite Lower in A. injection A as <-. rewrite CtxG in C. injection C as <-. exact BudgetOK. }
  assert (NextReach : reached md ge c next).
  { destruct Reach as (ticks & initial & start & Negative & First & Run). exists ticks,initial,start.
    split; [exact Negative|]. split; [exact First|exact (append_core _ _ _ _ _ Run Steps)]. }
  assert (Credit : balance w allow_locals c (lc_frame next) callers mem).
  { unfold balance in Reserve |- *. destruct allow_locals.
    - apply SelectReserved.extend. refine (SelectReserved.promote_spare _ _ _ _ _ _ _ Reserve Fresh Space).
      exact (SelectReserved.waiting_rows _ _ _ _ _ _ _ _ _ _ _ Chain Wait
        (SelectReserved.older_names _ _ _ _ _ Valid Plain Reads (proj2 (proj2 (proj2 Program))) Ready NextReach)).
    - assert (NoneHere := Objects eq_refl). assert (EmptyHere : locals = []) by exact (proj1 (proj1 SavedLocal) NoneHere). subst locals. destruct Reserve as [NoLocals Before]. split; [constructor; [now split|exact NoLocals]|].
      apply SelectBank.resume. eapply SelectBank.chain; [exact (SelectBank.refund w c [] m m Before eq_refl)|].
      intros _ Stable count _ FreeSpace. rewrite (surjective_pairing (local_space w)) in FreeSpace |- *.
      exact (Space Stable _ _ (Z.le_refl _) FreeSpace). }
  rewrite Cut. apply local_leaf.
  apply (RecordAt xs b Fresh Space next target t eq_refl).
  exact (SelectNamedEntry.enter w md os a mode ge c f st locals label tail j cs m fuel pt parent rc pd ls
    generic g first bs _ mem y body (address_of a last) im x Paid Credit Program Ready External Origin Reach Steps Past Neg
    Var Blocks Locals Resume Member F EntryAt Listed Image Typed Load Args Borrow Index
    ltac:(change (limit t - stack_slack + 8 <= stack t); lia) Aligned
    ltac:(change (depth (context x) + 8 <= stack t); lia) BackT Child Stack' All Roots).
Qed.
Theorem invoke {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md os {rt}
    (a : addresses rt (output_lines os)) (mode : routing a) ge c pc u K ro arrays f st locals label tail j cs m fuel d pt pd args g xs ys first bs
    rc parent before R raw pl im generic need ws res body x entry ls :
  let code := output_lines os in let s := call_machine c in let sy := Abi.module_symbols md in let lo := layout_of md in
  let r := binding_of rc d in
  let l := mkLConfig (mkLFrame f st locals None pt) cs m fuel in let lf := mkLFrame f st locals None (Exec label tail j) in
  let callers := (lf,pd)::cs in let links := frame_link rc parent::ls in
  let k := List.length (Abi.fast_params (fn_params g)) in let n := List.length (fn_params g) in
  let target := start os x in let cut := cuts os md in let rel := rep os md (inv_by w md os a ge allow_locals mode) in
  let program := SelectVariadicRoute.rest generic need ws res in
  balance w allow_locals c lf cs m -> saved_locals md c lf cs -> (allow_locals = false -> local_objects f = []) -> local_target g (context x) = true ->
  program_ok md ge -> ready w md c -> honest w rt -> compiles_to_amd64 md code -> returns_outside a c /\ services mode w md c ->
  (exists i, label_pc code (call_label c) = Some i) -> reached md ge c l -> LocatedReplay.replay md ge c l -> fuel < 0 ->
  backed c before -> active_frame w md os a c parent l before -> rc_framed rc = true -> frame_link rc parent <> 0 ->
  frame_link rc parent <> tls parent+16 -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  suspended md s cs parent before ls rc entry entry -> stack u <= stack entry ->
  chain md s callers entry entry links -> Forall2 (SelectSuspended.caller md rt entry) callers links ->
  waiting_all w md K m ro entry callers links -> retained_on w md c l entry K ro arrays ->
  backed c u -> retained_on w md c l u K ro arrays -> lock_state w (bytes u) (tls s) = released ->
  top_link s u = top_link entry entry -> limit u = limit s -> helper_prefix c u ->
  callers_linked w s u u -> mapped_slots w s K m u ->
  (forall p, stack entry <= p < stack s+8 -> bytes u p = bytes entry p) ->
  tls u = tls s -> get_reg S64 RBX u = tls s -> get_reg S64 RSI u = 8 * Z.of_nat (List.length args) ->
  SelectGenericSend.packet_at c (home_lower w K m ro u) u 0 args xs -> (List.length args <= 32)%nat ->
  reaches mode c pc u -> nth_error code pc = Some SelectVariadicRoute.helper ->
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
    lreachable ge lo l next /\ LocatedReplay.replay md ge c next) ->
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
  run_by mode FileCall.owned result ge lo cut rel c false l pc u.
Proof.
  exact (invoke_to (OutsideStep:=OutsideStep) (result:=result) w md os a mode ge c pc u K ro arrays f st locals label tail j cs m fuel d pt pd args g xs ys first bs
    rc parent before R raw pl im generic need ws res body x entry ls _ (fun _ _ _ _ _ _ _ _ State => State)).
Qed.
End CallerMode.
