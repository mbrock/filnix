(** Each call saves the state that its own return must restore. The
    younger frame inherits the thread and stack bounds, while the
    older frames keep their own register saves and return addresses. *)

From Stdlib Require Import List String Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance Steps.
From Nanofil Require Interval Evidence.
From Backend Require Import SelectCallee SelectWindows SelectHomes SelectInstall Amd64Survives SelectPacket SelectRelease SelectReservation.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditWorld Amd64AuditInterface
  Amd64AuditCompiler Amd64Compiled Amd64File Amd64StaticUsesLines Amd64LoopGuard
  Located LocatedAllocation Gimso SelectRep SelectStack SelectEntry SelectCall SelectReturn SelectMoves
  SelectDriver SelectInv SelectLocal SelectFragment SelectFile SelectCallRoots SelectDirect SelectLiveness.
From Backend Require Import SelectTransmit SelectImportLane SelectDirectSend SelectDirectPacket SelectRouting.
From Backend Require SelectMixed SelectMixedWire SelectLocalState.
From Backend Require Import SelectAdapterFrame.
From Backend Require SelectSuspended SelectRuntime SelectRetained SelectLet LocatedCuts SelectResult SelectWire SelectTrace.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require Import SelectInvoke.
From Backend Require RootKind ImageOrigin RootCarry RootDelivery.
From Backend Require RootSaved PacketRoot ProviderRoot RootScan RootPush BufferEntry OpenLocated OpenReplay SelectRun SelectReserved LocatedReplay SelectLocalStart.
Local Open Scope nat_scope.
From Backend Require Import RootSegment.
Local Open Scope Z_scope.
Section Call.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv).
Let sy := Abi.module_symbols md.
Let lo := layout_of md.
Hypothesis Honest : SelectRuntime.honest w rt.
Lemma replay_steps c l next : program_ok md ge -> In (IFunc (call_function c)) md -> LocatedReplay.replay md ge c l ->
  local_path ge (layout_of md) [] l next -> LocatedReplay.replay md ge c next.
Proof.
  intros (V & P & R & Env0) M Replay Steps. revert Replay.
  induction Steps as [x y (Step & _ & Same & _)|x|x y z _ A _ B]; auto.
  intro Old. eapply OpenReplay.open_replay_member; [exact V|exact P|exact R|exact Env0|exact M|exact Old|
    now apply OpenLocated.located_core|now apply Identity.persists_same|rewrite Same;exact (proj1 Old)|rewrite Same;exact (proj1 (proj2 Old))].
Qed.
(** A fixed child can suspend an allocating caller once the caller has
    finished its declarations. The public adapter owns no such objects. *)
Theorem invoke_segment_with (allow_locals : bool) {result : FileCall.exit_contract} (LocalExit : SelectCall.local_exit result) (route : routing a) base c s u pc f st locals b lead rest j cs m fuel pl rc d name sig args xs zs
    g first bs init dst :
  let outer := call_machine base in let pm := lo_place lo f in
  let res := binding_of rc d in
  let private := private_callee rc name in
  let target := if private then private_label (name_text name) else impl_symbol sig (name_text name) in
  let call := Call res (Global name) args in let pt := Exec b (lead ++ call::rest) j in
  let l := mkLConfig (mkLFrame f st locals None pt) cs m fuel in
  let lf := mkLFrame f st locals None (Exec b rest j) in let callers := (lf,mkPending res None)::cs in
  let ws := Abi.fast_args args in let pop := reservation ws in
  let resume := SelectCall.continuation private (pc + List.length (direct_setup rc private ws))%nat in
  let lines := direct_send rc private ws target in
  stays_on route lines ->
  forall test : PacketRoot.adapter c = true, RootDelivery.indexed_with w md os a ge base allow_locals OutsideStep route c l pc u ->
  active_frame w md os a base s l u -> fuel < 0 -> Fuse.prepared_insts lead = [] ->
  In (IFunc f) md -> SelectSuspended.call_suffix lf -> Abi.lower_function sy f = Some pl ->
  allocated_context sy f pl = Some rc -> rc_framed rc = true -> depth rc mod 16 = 0 ->
  (if allow_locals then local_objects (call_function c) = [] else local_objects f = []) ->
  SelectLocalState.done_at lf -> local_home pm rc d ->
  SelectMixed.mixed rc s u (view pm st)
    (fun lw cap => forall K ro, SelectRetained.active_demands w md c l u K ro -> SelectRuntime.home_lower w K m ro u lw cap)
    args xs zs ->
  supported private ws ->
  ((List.length zs <= 4)%nat \/ private = SelectWire.direct_mode md g) ->
  0 <= pop <= stack_slack - 16 ->
  find_fn ge name = Some (Semantics.Defined g) ->
  fn_ret g = type_of rc d -> map fst (fn_params g) = map arg_class args -> fn_blocks g = first::bs -> variadic_func g = false ->
  (forall p r, Abi.lower_function sy g = Some p -> allocated_context sy g p = Some r -> depth r + 8 <= stack u - pop - 8) ->
  (forall entry, packet_at g xs (SelectWire.direct_args md g) entry ->
    loaded (lo_place lo g) (bindings g xs) (init entry)) ->
  label_pc (output_lines os) target = Some dst -> cuts os md dst = true ->
  resume_suffix md os resume -> caller_window md os f st locals b rest j cs rc d pop resume ->
  (forall m fuel, exists x, site os md x (mkLConfig lf cs m fuel) resume) ->
  resume = (pc + List.length lines)%nat -> placed_at (output_lines os) pc lines ->
  (forall i, (pc < i < resume)%nat -> cuts os md i = false) ->
  (local_objects g <> [] -> SelectLocalState.nested_kind md g /\ SelectRuntime.nested md) ->
  (forall entry, SelectWire.direct_seed rt md (mkFunctionCall target g xs m entry) (bindings g xs) (init entry)) ->
  (exists x, In x (items md) /\ dst = start os x /\ (action x = Entry \/ action x = PrivateEntry) /\ g = fn x /\
    SelectLayout.listing os (index x) (fn x) (lowered x) (context x) /\
    (action x = Entry -> has_private_entry (entry_plan (fn x) (lowered x)) = true ->
      shim (fn x) (lowered x) (context x) = [label (private_label (cx_name (rc_cx (context x))))])) ->
  run_by route (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo (cuts os md)
    (rep os md (RootDelivery.indexed_with w md os a ge base allow_locals OutsideStep route)) c false l pc u.
Proof.
  intros outer pm res private target call pt l lf callers ws pop resume lines Stay Adapter [[Facts Outside Origin Program Path Replay Map0 Exit _ _ Roots Live Bank] [Actual Account]] State Neg Skip
    Member Suffix Plan Ctx Framed Depth LimitLocals Done Result Given Types Mode Room Find Ret Params Blocks Fixed Reserve Load Label Cut
    Resume Window Site Len Here Inside Nested Seed (x & Item & Start & Kind & Fn & Listed & Shim).
  pose proof Program as (Valid & Plain & Reads & Env).
  assert (Target : forall p r, Abi.lower_function sy g = Some p -> allocated_context sy g p = Some r -> SelectRuntime.local_target g r = true).
  { destruct (local_objects g) eqn:Obj; [intros; unfold SelectRuntime.local_target; now rewrite Obj|].
    destruct (Nested ltac:(discriminate)) as [[Var|[_ [_ Paid]]] _]; [congruence|exact Paid]. }
  assert (Complete : saved_locals md base lf cs).
  { split; [now apply SelectRest.complete|]. intro Has. destruct (Live Has) as (Kind0 & Origin0 & _). split; [|exact Kind0].
    right. destruct Origin0 as [Same|N]; [|exact N]. exfalso. apply Has.
    destruct allow_locals; [rewrite <- Same in LimitLocals|]; exact LimitLocals. }
  pose proof (RootCarry.setup _ _ _ _ _ _ Adapter _ Facts Exit) as Ready.
  assert (Back : PacketRoot.backed c u) by (unfold ImageOrigin.backed,ImageOrigin.lent in Map0; now rewrite Adapter in Map0).
  pose proof (RootSaved.root _ _ _ _ Ready) as RootFrame.
  pose proof (ProviderRoot.below _ _ RootFrame) as Below. fold outer in Below.
  destruct RootFrame as (_ & (_ & _ & _ & _ & TLS & Lim & _) & _). fold outer in TLS,Lim.
  destruct (RootSaved.limits _ _ _ _ Ready) as (LowerBound & Apart0 & _).
  destruct (RootCarry.lookup _ _ _ _ _ _ Adapter _ Exit) as (apc & Addr & Lookup0).
  pose proof State as [(p & q & P & Q & Body) _ Area _ [ls [Chain Count]] _ Cont Align Limit _].
  change (Abi.lower_function sy f = Some p) in P. rewrite Plan in P. injection P as <-.
  change (allocated_context sy f pl = Some q) in Q. rewrite Ctx in Q. injection Q as <-.
  specialize (Area _ _ Plan Ctx). pose proof (body_frame _ _ _ _ _ Body) as Frame.
  destruct (RootPush.call_space _ _ _ _ _ _ _ _ _ Ready Back Chain Frame Area Framed Align Depth)
    as (Range & Floor & Aligned & RootPush & Apart & NZ & Sep & off & Slot & Fits & Low & Bot & Pos & Access).
  assert (Bound : (resume < List.length (output_lines os))%nat).
  { pose proof (caller_lines md os _ _ _ _ _ _ _ _ _ _ _ Window) as At. unfold release in At. destruct (pop >? 0),d as [[]|p n| ]; specialize (At 0%nat _ eq_refl); rewrite Nat.add_0_r in At;
      apply nth_error_Some; congruence. }
  pose proof (private_bounds md f pl rc s u Valid Member Plan Ctx Framed Area) as Bounds.
  pose proof (direct_resume a pc (direct_setup rc private ws) rc private target Here Bound) as Lookup.
  destruct (current_call w md os a base s f cs Cont) as (parent & Eq & Borrow).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & SameLimit & SameThread).
  assert (LowStack : 0 <= limit outer - stack_slack /\
    (tls outer + 24 <= limit outer - stack_slack \/ stack outer + 8 <= tls outer)).
  { lia. }
  fold outer in High,SameLimit,SameThread.
  assert (AccessAll : forall p, stack u - pop - 8 <= p -> p + 8 <= stack u -> accessible S64 p u = true).
  { intros. apply (RootScan.stack_word _ _ _ _ _ (RootSaved.ready _ _ _ _ Ready) Back); lia. }
  pose proof (local_run _ _ _ _ _ (local_locations ge lo [] f st locals cs b lead (call::rest) j m fuel Skip)) as Prefix.
  pose proof (direct_transmit (result:=result) md outer a parent ge pc f st locals b rest j cs m fuel res name dst args xs zs
    (fun lw cap => forall K ro, SelectRetained.active_demands w md c l u K ro -> SelectRuntime.home_lower w K m ro u lw cap)
    g first bs init pl rc u ls off l target Prefix) as Run.
  cbn zeta in Run. rewrite <- Eq in Run.
  assert (Unique : forall n k, In (k,n) (fn_params g) -> In (P,n) (fn_params g) -> k = P).
  { pose proof (find_fn_in _ _ _ Find) as G. rewrite (proj1 Env) in G.
    intros n k A B. apply (LocatedCuts.unique_class _ n k P (valid_function_temps _ _ Valid G));
      unfold function_temps,Abi.body_params; rewrite Fixed; apply in_or_app; left; apply in_map_iff.
    - now exists (k,n).
    - now exists (P,n). }
  fold ws pop in Run.
  specialize (Run Chain Plan Ctx Body Area Given Types Find Params Blocks Fixed Unique Load Slot Fits Low Bot Pos Access Label Bound
    Mode Room ltac:(lia) ltac:(lia) Floor AccessAll ltac:(lia) Limit ltac:(rewrite (proj1 (proj2 Frame)); exact Bounds) ltac:(auto)).
  match type of Run with fragment _ _ _ _ _ ?post _ _ _ _ => assert (Outer : fragment_with BufferEntry.owned result a c ge lo post lines pc l u) end.
  { eapply (adapter_fragment LocalExit); [exact (RootSaved.root _ _ _ _ Ready)|rewrite Addr;exact Lookup0|].
    destruct Borrow as [->|[Borrow [at' Local]]]; [exact Run|]. rewrite Eq in Chain,Local.
    eapply (nested_fragment LocalExit); [exact Chain|exact Borrow|exact Local|exact Run]. }
  destruct lines; [unfold resume,SelectCall.continuation in Len; destruct private; cbn in Len; lia|].
  refine (segment_local route c ge lo (cuts os md) (rep os md (RootDelivery.indexed_with w md os a ge base allow_locals OutsideStep route)) _ resume l _ _ _ _ _
    Stay (rt_refl _ _ _) Here (eq_sym Len) Inside Outer).
  intros dest next entry where' Reach (-> & -> & Address & SP & Base & Map & Bytes & [Saved Child] & Pair) To.
  assert (Landing : line_at a (caller_pc entry) = Some resume) by (rewrite Address; exact Lookup).
  change (label_pc (output_lines os) target = Some where') in To. rewrite Label in To. injection To as <-.
  rewrite Framed in Child. split; [exact Cut|]. split.
  { exists x. refine (conj Item (conj Fn (conj Listed _))). unfold matches.
    destruct Kind as [K|K]; rewrite K; split; [exact Start|exists first,bs; now rewrite <- Fn|exact Start|exists first,bs; now rewrite <- Fn]. }
  split.
  2: { split; [|exact Account]. destruct Actual as (z & init0 & fst0 & N & Begin & Steps).
    exists z,init0,fst0. split; [exact N|]. split; [exact Begin|]. eapply rt_trans; [exact Steps|now apply OpenLocated.lift_run]. }
  fold ws pop in SP,Bytes.
  assert (Args : packet_at g xs (SelectWire.direct_args md g) entry).
  { intros env Init. exact (packet_pair _ _ _ _ (Pair env Init)). }
  assert (Back' : PacketRoot.backed c entry) by (intros p H; rewrite Map; now apply Back).
  assert (Change : private_change outer u entry).
  { intros p Away. split; [apply Bytes; lia|now rewrite Map]. }
  assert (Same : forall p, stack s <= p -> bytes entry p = bytes u p) by (intros; apply Bytes; lia).
  destruct (SelectMixedWire.wire_layout ws) as (_ & _ & Al & _ & Indices). fold pop in Al,Indices.
  assert (Align' : stack entry mod 16 = 8) by (rewrite SP,Zminus_mod,(Zminus_mod (stack u) pop),Aligned,Al; reflexivity).
  assert (Size : List.length xs = List.length (fn_params g)).
  { apply (f_equal (@List.length class)) in Params. rewrite !length_map in Params.
    now rewrite (proj1 (SelectMixed.mixed_size _ _ _ _ _ _ _ _ Given)),Params. }
  assert (Incoming : forall K ro, SelectRetained.active_demands w md c l u K ro -> SelectRuntime.metadata_kept w u entry ->
    SelectRetained.incoming_roots w md K m ro entry (lc_frame (entry_state g (init entry) first callers m fuel))).
  { intros K ro Active Meta. unfold SelectRetained.incoming_roots. cbn [entry_state lc_frame lf_fn].
    rewrite (SelectRetained.fixed_body_params g Fixed), Fixed. intros n Param.
    assert (Temp : In (n,P) (pm_temps (lo_place lo g))).
    { unfold lo,layout_of. rewrite LocatedNeed.allocated_inventory. unfold function_temps,Abi.body_params. rewrite Fixed.
      apply in_or_app. left. apply in_map_iff. now exists (P,n). }
    pose proof (fun x => Load entry Args n P x Temp) as Loaded.
    set (world := World entry m ro (fun _ => CNone)).
    pose proof (Pair world eq_refl) as Paired.
    destruct (packet_root _ _ _ _ _ Paired Param) as (addr & low & p & lw & Src & Val & Word & Root).
    exists addr,low,p,lw. split; [exact Src|].
    split; [now apply Loaded|]. split; [exact Word|].
    eapply SelectRetained.home_change with (K:=K) (m:=m) (ro:=ro); [exact (Root K ro Active)|reflexivity|auto|auto|auto|exact Meta]. }
  pose proof (RootPush.push_live w md ge base c f st locals b lead rest j cs m fuel res None call g first bs (init entry)
    pl rc s u ls entry entry (proj1 Done) Framed Live eq_refl (Single.call_defs _ _ _) Valid Plain Reads Env Ready Path Roots Skip Blocks Plan Ctx Body Chain (ex_intro _ rt Count)
    Saved eq_refl Child Map Change (fun p P _ => Same p P) (ex_intro _ os (ex_intro _ rt (ex_intro _ a
      (conj (SelectRuntime.linked_origins _ _ Honest) (conj Back (conj Member State)))))) Incoming) as NextRoots.
  assert (Arrive : incoming_frame w md os a base (mkFunctionCall target g xs m entry) callers fuel).
  2: { constructor; try assumption.
    - destruct Path as (z & init0 & fst0 & N & Begin & Steps). exists z,init0,fst0. split; [exact N|].
      split; [exact Begin|eapply append_core; eassumption].
    - pose proof (proj1 (PacketRoot.Generic.initial_call _ _ _ (RootSaved.ready _ _ _ _ Ready))) as M.
      pose proof (replay_steps c l _ Program M Replay
        (local_locations ge lo [] f st locals cs b lead (call::rest) j m fuel Skip)) as Old.
      eapply OpenReplay.open_replay_member; [exact Valid|exact Plain|exact Reads|exact Env|exact M|exact Old| |
        apply Identity.persists_same; reflexivity|exact (proj1 Old)|exact (proj1 (proj2 Old))].
      apply OpenLocated.located_core. eapply SelectCall.suspend with (g:=g) (xs:=xs)
        (fr:=Semantics.mkFrame g (bindings g xs) (SelectLocalStart.pending g) None (Enter (b_label first) None));
        [|exact Find|exact (SelectCall.packet_frame_at _ _ _ _ Size Blocks Fixed)|exact (Load entry Args)].
      exact (SelectMixed.mixed_values _ _ _ _ _ _ _ _ ge Given).
    - unfold ImageOrigin.backed,ImageOrigin.lent. now rewrite Adapter.
    - exact (RootCarry.carry _ _ _ _ _ _ Adapter _ _ Ready Exit (rt_step _ _ _ _ (RootSaved.spill _ _ _ _ _ _ Change))).
    - intros _ Bad. discriminate.
    - left. split; [now exists x|]. unfold entry_state. refine (arriving w md os a base (mkFunctionCall target g xs m entry)
        (Semantics.mkFrame g (bindings g xs) (SelectLocalStart.pending g) None (Enter (b_label first) None))
        (init entry) callers fuel dst entry (SelectCall.packet_frame_at _ _ _ _ Size Blocks Fixed) (Load entry Args) (Seed entry) Arrive _).
      exists x. split; [exact Item|]. split; [exact Start|]. destruct Kind as [K|K]; rewrite K.
      + split; [reflexivity|]. intro H. right. split; [discriminate|exact (Shim K H)].
      + unfold SelectInstall.before_setup,SelectEntry.same_base. repeat split; reflexivity.
    - intros Has. destruct (Nested Has) as [Kind0 N]. split; [intros; exact Kind0|]. split; [now right|discriminate].
    - destruct allow_locals.
      + apply SelectReserved.extend. exact Bank.
      + pose proof (proj1 Done LimitLocals) as NoLs. change (locals = []) in NoLs.
        split; [constructor; [now split|exact (proj1 Bank)]|].
        pose proof (proj2 Bank) as Budget. cbn [l lc_frame lf_locals] in Budget. rewrite NoLs in Budget.
        exact (SelectBank.resume w c m _ (SelectBank.refund w c [] m m Budget eq_refl)). }
  destruct NextRoots as (K & ro & arrays & Heap & _).
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Saved)))))) as Thread.
  assert (Packet : packet_bytes (mkFunctionCall target g xs m entry) = pop).
  { change (stack_bytes (stack_words g) = pop). unfold stack_words,typed_locations.
    now rewrite (SelectMixed.mixed_classes _ _ _ _ _ _ _ _ _ Given Params). }
  assert (Slots : forall i, In (LocStack i) (inputs g) -> 0 <= i /\ 8*i + 8 <= pop).
  { unfold inputs,typed_locations. rewrite (SelectMixed.mixed_classes _ _ _ _ _ _ _ _ _ Given Params). exact Indices. }
  pose proof (proj1 (proj2 (chain_bounds _ _ _ _ _ _ Child))) as EntryLimit. fold outer in EntryLimit.
  refine (RootPush.push_snapshot w md os a Valid Honest c base f st locals b rest j cs m fuel pl rc s u ls entry d resume pt target g xs Ready (RootSaved.backing _ _ _ _ Ready _ Back) Neg State
    (SelectRetained.metadata_at _ _ _ _ _ _ _ _ Heap) Change Same ltac:(fold outer; lia) ltac:(lia) Align' (or_introl Ret) Size _ _ _ Args
    Chain Count Saved Child Framed NZ Member Suffix Plan Ctx Complete Result Resume _ Site Landing _ _ Fixed Target).
  - right. intros i At. specialize (Slots i At). cbn [call_machine]. fold outer. lia.
  - intros i At. exact (proj1 (Slots i At)).
  - intros p r Lower Alloc. specialize (Reserve _ _ Lower Alloc). lia.
  - now rewrite Packet.
  - now rewrite Packet.
  - rewrite Packet. lia.
Qed.

(** A caller that saves no objects uses the original call rule. *)
Theorem invoke_segment {result : FileCall.exit_contract} (LocalExit : SelectCall.local_exit result) (route : routing a) base c s u pc f st locals b lead rest j cs m fuel pl rc d name sig args xs zs
    g first bs init dst :
  let outer := call_machine base in let pm := lo_place lo f in
  let res := binding_of rc d in
  let private := private_callee rc name in
  let target := if private then private_label (name_text name) else impl_symbol sig (name_text name) in
  let call := Call res (Global name) args in let pt := Exec b (lead ++ call::rest) j in
  let l := mkLConfig (mkLFrame f st locals None pt) cs m fuel in
  let lf := mkLFrame f st locals None (Exec b rest j) in let callers := (lf,mkPending res None)::cs in
  let ws := Abi.fast_args args in let pop := reservation ws in
  let resume := SelectCall.continuation private (pc + List.length (direct_setup rc private ws))%nat in
  let lines := direct_send rc private ws target in
  stays_on route lines ->
  forall test : PacketRoot.adapter c = true, RootDelivery.indexed w md os a ge base OutsideStep route c l pc u ->
  active_frame w md os a base s l u -> fuel < 0 -> Fuse.prepared_insts lead = [] ->
  In (IFunc f) md -> SelectSuspended.call_suffix lf -> Abi.lower_function sy f = Some pl ->
  allocated_context sy f pl = Some rc -> rc_framed rc = true -> depth rc mod 16 = 0 ->
  local_objects f = [] -> locals = [] -> saved_locals md base lf cs -> local_home pm rc d ->
  SelectMixed.mixed rc s u (view pm st)
    (fun lw cap => forall K ro, SelectRetained.active_demands w md c l u K ro -> SelectRuntime.home_lower w K m ro u lw cap)
    args xs zs ->
  supported private ws ->
  ((List.length zs <= 4)%nat \/ private = SelectWire.direct_mode md g) ->
  0 <= pop <= stack_slack - 16 ->
  find_fn ge name = Some (Semantics.Defined g) ->
  fn_ret g = type_of rc d -> map fst (fn_params g) = map arg_class args -> fn_blocks g = first::bs -> variadic_func g = false ->
  (forall p r, Abi.lower_function sy g = Some p -> allocated_context sy g p = Some r -> depth r + 8 <= stack u - pop - 8) ->
  (forall entry, packet_at g xs (SelectWire.direct_args md g) entry ->
    loaded (lo_place lo g) (bindings g xs) (init entry)) ->
  label_pc (output_lines os) target = Some dst -> cuts os md dst = true ->
  resume_suffix md os resume -> caller_window md os f st locals b rest j cs rc d pop resume ->
  (forall m fuel, exists x, site os md x (mkLConfig lf cs m fuel) resume) ->
  resume = (pc + List.length lines)%nat -> placed_at (output_lines os) pc lines ->
  (forall i, (pc < i < resume)%nat -> cuts os md i = false) ->
  local_objects g = [] -> (forall entry, SelectWire.direct_seed rt md (mkFunctionCall target g xs m entry) (bindings g xs) (init entry)) ->
  (exists x, In x (items md) /\ dst = start os x /\ action x = Entry /\ g = fn x /\
    SelectLayout.listing os (index x) (fn x) (lowered x) (context x) /\
    (has_private_entry (entry_plan (fn x) (lowered x)) = true ->
      shim (fn x) (lowered x) (context x) = [label (private_label (cx_name (rc_cx (context x))))])) ->
  RootDelivery.calls OutsideStep w md os a route ge c result (RootKind.Adapter base test) false l pc u.
Proof.
  intros outer pm res private target call pt l lf callers ws pop resume lines Stay Test Inv State Neg Skip
    Member Suffix Plan Ctx Framed Depth Empty _ [Done _] Home Given Types Mode Room Find Ret Params Blocks Fixed Reserve Load Label Cut
    Resume Window Site Len Here Inside NoneHere Seed (x & Item & Start & Kind & Fn & Listed & Shim).
  apply RootDelivery.adapter.
  refine (invoke_segment_with false LocalExit route base c s u pc f st locals b lead rest j cs m fuel pl rc d name sig args xs zs
    g first bs init dst Stay Test Inv State Neg Skip Member Suffix Plan Ctx Framed Depth Empty
    (SelectCallRoots.empty_done lf Empty (proj1 Done Empty) Suffix) Home Given Types Mode Room Find
    Ret Params Blocks Fixed Reserve Load Label Cut Resume Window Site Len Here Inside _ Seed _).
  - intro Has. contradiction.
  - exists x. exact (conj Item (conj Start (conj (or_introl Kind) (conj Fn (conj Listed (fun _ => Shim)))))).
Qed.
End Call.

(** The caller can still read any pointer that was live across the call.
    The collector recorded those pointers before the child ran. *)
From Stdlib Require Import String List Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps.
From Backend Require Import Asm Amd64Step Plan Layout Regs Amd64Memory Amd64Word Amd64Machine Amd64AllocatedHome Amd64Flow Amd64ProcedureLoop
  Amd64StaticUsesLines Amd64AuditCompiler Amd64Compiled Amd64File Located LocatedAllocation Gimso
  SelectLayout SelectFile SelectRep SelectFragment SelectEntry SelectCall SelectDriver
  SelectStack SelectReturn SelectMoves SelectReservation SelectRelease SelectMap SelectMapFlow SelectMapMove SelectMapLocal.
From Backend Require SelectMapOrigin SelectMapKeep SelectAuxPrivate SelectAuxRow.
From Backend Require Import SelectImportLane.
From Backend Require SelectSuspended SelectRuntime SelectHomes SelectInstall SelectWire SelectRetained SelectPoll LocatedNeed LocatedReplay SelectResult.
From Backend Require Import SelectLiveness SelectFlow SelectAdapterFrame.
From Backend Require SelectForwardWindow SelectForwardTrace SelectLocalState SelectLocalKeep SelectLocalHomes LocatedMemory.
From Backend Require Import SelectRouting Amd64Procedure Amd64LoopGuard.
From Backend Require SelectRun OpenLocated.
From Backend Require SelectBank SelectReleaseLocals SelectRest.
From Nanofil Require Identity.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require Import SelectInv SelectFramedCall SelectRetained.
From Backend Require RootSaved OpenReplay ProviderRoot ColdOrigin PacketRoot.
Import ListNotations.
Local Open Scope Z_scope.
Section File.
Context (w : SelectRuntime.world) (md : Syntax.module) (outputs : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines outputs)) (ge : genv).
Let lo := layout_of md.
Lemma adapter_return_roots b c s parent u v caller pl pd skip lf cs m fuel st fr K ro arrays links {prior : Memory.mem} {allow_locals : bool} :
  let l := mkLConfig fr ((lf,pd)::cs) prior fuel in let next := mkLConfig (with_store lf st) cs m fuel in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  RootSaved.setup w md c b -> reached md ge c l -> lstep ge lo l next ->
  chain md (call_machine b) ((lf,pd)::cs) s u links ->
  SelectRetained.waiting_all w md K m ro u ((lf,pd)::cs) links ->
  SelectRetained.retained_on w md c (mkLConfig fr ((lf,pd)::cs) m fuel) u K ro arrays ->
  (top_link (call_machine c) v = top_link s s -> SelectRuntime.metadata_kept w u v ->
    mapped_slots w (call_machine c) K m v) ->
  SelectRuntime.lock_state w (bytes u) (tls (call_machine c)) = SelectRuntime.released ->
  saved_locals md c lf cs -> balance w allow_locals c lf cs m ->
  Abi.lower_function (Abi.module_symbols md) (lf_fn lf) = Some pl ->
  allocated_context (Abi.module_symbols md) (lf_fn lf) pl = Some caller -> rc_framed caller = true ->
  (forall n, In (n,P) (pm_temps (lo_place lo (lf_fn lf))) -> ~ In n skip -> ~ In n (Single.result_names (pd_res pd))) ->
  (forall name pred, lf_at lf <> Enter name pred) ->
  top_link s s = frame_link caller parent -> tls parent = tls (call_machine c) ->
  (stack (call_machine b) + 8 <= tls s \/ tls s + 24 <= stack s)%Z ->
  mapped v = mapped u -> private_change (call_machine c) u v ->
  (forall p, (stack s + 8 <= p < stack (call_machine b) + 8)%Z -> bytes v p = bytes u p) ->
  (exists t, frame caller parent t /\ bytes t = bytes v /\ get_reg S64 RBP t = get_reg S64 RBP v) ->
  (SelectRuntime.metadata_kept w u v -> SelectRetained.demands w md K m ro v (with_store lf st) (get_reg S64 RBP v) skip ->
    SelectRetained.current_demands skip w md c next v K ro) -> SelectRetained.resident_with skip w md c next v /\ SelectLocalState.live w md c next v.
Proof.
  intros l next Valid Plain Keep Env Ready Path Step Chain Waiting Roots Slots Free Objects Bank Plan Ctx Framed Unique Point Head TLS
    Apart Map Private Same (t & Frame & SameBytes & SameBP) Finish.
  assert (BP : get_reg S64 RBP v = (stack parent - 8)%Z) by (rewrite <- SameBP; exact (proj1 Frame)).
  assert (Top : top_link (call_machine c) v = frame_link caller parent).
  { pose proof (frame_top _ _ _ Frame) as T. rewrite Framed in T. unfold top_link in *. now rewrite <- TLS,<- SameBytes. }
  assert (Pres : preservation w md c) by (apply ColdOrigin.source_preservation,ColdOrigin.source_entry; right; exact (RootSaved.ready _ _ _ _ Ready)).
  pose proof (private_metadata_by _ _ _ _ _ Pres Private) as Meta.
  pose proof (proj1 (PacketRoot.Generic.initial_call _ _ _ (RootSaved.ready _ _ _ _ Ready))) as Member.
  pose proof (SelectRetained.waiting_change _ _ _ _ _ _ _ _ _ _ _ m Chain Waiting eq_refl (SelectRetained.same_rows _ _) Meta Same) as Updated.
  pose proof (chain_links _ _ _ _ _ _ (SelectPoll.suspended_bytes _ _ _ _ _ _ _ Chain Same)) as Prefix.
  destruct (RootSaved.root _ _ _ _ Ready) as (_ & (_ & _ & _ & _ & Thread & _ & BaseHead & _) & _).
  assert (EqHead : top_link (call_machine b) (call_machine b) = top_link (call_machine c) (call_machine c)) by
    (unfold top_link in *; now rewrite Thread).
  rewrite EqHead in Prefix.
  destruct links as [|link tail]; [contradiction|]. destruct Updated as [Saved Rest].
  destruct Prefix as [Eq [_ Prefix]]. rewrite Head in Eq. subst link.
  assert (Base : SelectRest.linked_bp md (lf_fn lf) v (frame_link caller parent)).
  { intros p r P C. rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
    split; [exact Framed|unfold frame_link,at_slot; lia]. }
  pose proof (SelectRest.resume_room w md c K m ro u lf pd cs _ _ _ _ _ pl caller
    (PacketRoot.Generic.initial_locals _ _ _ (RootSaved.ready _ _ _ _ Ready)) (proj1 Objects)
    (balance_base _ _ _ _ _ _ Bank) Chain Waiting Plan Ctx) as Room.
  destruct (SelectRest.resume_local w md c next v K ro pd _ lf Point eq_refl eq_refl eq_refl
    Room (proj2 Objects) Base Saved) as (Live & Homes & Excluded).
  split; [|exact Live]. pose proof (proj1 Saved) as First.
  exists K,ro,arrays. split.
  - destruct (SelectRetained.retained_change_by _ _ _ _ _ _ _ _ _ Pres Roots Map Private). constructor; assumption.
  - split; [exact (conj Excluded Homes)|]. split; [|split].
    + apply (Finish Meta). intros n ptr Class Need Not Read off Low. cbn [lf_fn with_store lf_at lf_store] in Class,Need,Read,Low.
        rewrite <- (LocatedNeed.allocated_inventory (Abi.module_symbols md) (lf_fn lf)) in Class.
        pose proof (Unique _ Class Not) as Old.
        rewrite (LocatedNeed.allocated_inventory (Abi.module_symbols md) (lf_fn lf)) in Class.
        rewrite BP. replace (stack parent - 8)%Z with (frame_link caller parent + cx_base (rc_cx caller))%Z by (unfold frame_link,at_slot; lia).
        pose proof (SelectLiveness.return_pointer_member md ge c l next Valid Plain Keep Env Member Path Step lf pd eq_refl n Need Class Old) as ReadEq.
        unfold next in ReadEq. cbn [lf_store lc_frame with_store] in ReadEq. rewrite ReadEq in Read.
        exact (First _ _ Plan Ctx n ptr Class Need Old Read off Low).
    + unfold SelectRetained.caller_demands,next. cbn [lc_frame with_store lf_at].
      destruct (lf_at lf) as [|name pred|] eqn:E; [|now elim (Point _ _ eq_refl)|];
        exists tail; split; [exact Rest| |exact Rest|]; intros _ p q P Q; cbn [lc_frame lf_fn with_store] in P,Q;
        rewrite Plan in P; injection P as <-; rewrite Ctx in Q; injection Q as <-; rewrite Framed,Top; exact Prefix.
    + split; [exact (Slots (eq_trans Top (eq_sym Head)) Meta)|].
      exact (eq_trans (proj2 (entry_stable _ _ _ Pres _ _ _ (SelectRetained.history_at _ _ _ _ _ _ _ _ Roots) Private)) Free).
Qed.
End File.

(** A void return restores the saved registers without introducing a new
    result. We refresh the caller's store and recover the pending cut. *)
From Backend Require Import SelectFlight.
From Backend Require RootKind RootCut RootDelivery ImageOrigin RootCarry.
Section File.
Context (w : SelectRuntime.world) (md : Syntax.module) (outputs : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines outputs)) (ge : genv).
Let lo := layout_of md.
From Backend Require SelectFramed SelectTrack.
Context (hs : nat -> nat -> havoc).
Definition adapter_returned_void base c inner l links v :=
  let s := call_machine inner in let outer := call_machine base in
  SelectFramed.restored inner (caller_pc s) v /\ PacketRoot.backed c v /\
  SelectRuntime.word_at v (tls s) = limit s /\ callers_linked w outer s v /\
  (forall x, stack s + 8 <= x < stack outer + 8 -> bytes v x = bytes s x) /\
  get_reg S64 RAX v = 0 /\ exists K ro arrays,
    SelectRetained.retained_on w md c l v K ro arrays /\
    SelectRetained.waiting_all w md K (lc_mem l) ro v (lc_callers l) links /\
    SelectMap.mapped_slots w (call_machine c) K (lc_mem l) v /\
    SelectRuntime.lock_state w (bytes v) (tls (call_machine c)) = SelectRuntime.released.

Theorem adapter_resume_void_with allow_locals (mode : routing a) base c inner lf cs m fuel rc resume parent before rest links f st b v :
  let s := call_machine inner in let pd := mkPending CVoid None in
  let l := mkLConfig (mkLFrame f st [] None (Exec b [] JRetVoid)) ((lf,pd)::cs) m fuel in
  let next := mkLConfig (with_store lf (refresh (lf_store lf) v)) cs m fuel in
  ImageOrigin.facts w md c -> program_ok md ge -> RootSaved.setup w md c base -> returns_outside a c /\ RootKind.support w md outputs a mode c ->
  (exists j, label_pc (output_lines outputs) (call_label c) = Some j) ->
  reached md ge c l -> LocatedReplay.replay md ge c l -> fn_ret f = RVoid ->
  saved_continuation md outputs a s (packet_bytes inner) lf cs m fuel rc (SelectImportLane.General (SelectResult.Plain None)) resume ->
  suspended md (call_machine base) cs parent before rest rc s s ->
  rc_framed rc = true -> frame_link rc parent <> 0 -> backed base before ->
  active_frame w md outputs a base parent (mkLConfig lf cs m fuel) before ->
  frame_ready (mkLConfig lf cs m fuel) -> chain md (call_machine base) ((lf,pd)::cs) s s links ->
  (stack (call_machine base) + 8 <= tls s \/ tls s + 24 <= stack s) ->
  saved_locals md c lf cs -> balance w allow_locals c lf cs m -> adapter_returned_void base c inner l links v ->
  forall u, RootKind.anchor w md outputs a c base u ->
  clos_refl_trans _ (RootSaved.write w md c base) u v ->
  lstep ge lo l next /\ RootCut.current w md outputs a ge allow_locals (RootKind.support w md outputs a mode) [] c base next resume v.
Proof.
  intros s pd l next Facts [Valid [Plain [Reads Env]]] Ready Outside Start Path Replay Ret
    (_ & Suffix & Window & Site & Point & Address & Room & Stack & pl & Plan & Ctx & _)
    Suspended Framed NZ Back Old Control Chain Apart Saved Reserved
    ([_ [SP [BP [Regs Top]]]] & Map & Limit & Links & Same & Clear & K & ro & arrays & Heap & Waiting & Slots & Free) u Exit Writes.
  pose proof (proj1 (PacketRoot.Generic.initial_call _ _ _ (RootSaved.ready _ _ _ _ Ready))) as Member.
  destruct (RootSaved.root _ _ _ _ Ready) as (_ & (_ & _ & _ & _ & Thread & Lim & _) & _).
  pose proof (RootSaved.backing _ _ _ _ Ready _ Map) as Mapped.
  pose proof Old as [(p & q & P & Q & Body) _ _ _ _ _ _ _ _].
  cbn [lc_frame lf_fn] in P,Q. rewrite Plan in P. injection P as <-. rewrite Ctx in Q. injection Q as <-.
  assert (Restored : forall h, body (function_placement (Abi.module_symbols md) (lf_fn lf)) rc parent
    (refresh (lf_store lf) v) (released (packet_bytes inner) h v)).
  { intro h. pose proof (released_body md (call_machine base) lf cs s v parent rest pl rc before (packet_bytes inner) h
      Suspended Same Plan Ctx Body BP Top Regs SP (proj1 Room) Stack) as Fresh.
    unfold released in *. destruct (packet_bytes inner >? 0); exact Fresh. }
  assert (Step : lstep ge lo l next).
  { eapply lstep_return with (s1:=refresh (lf_store lf) v) (c':=mkConfig (frame_of lo lf) (callers_of lo cs) m fuel);
      [apply step_next|reflexivity|apply refresh_loses|].
    - reflexivity.
    - split; [intros n k H [Bad|Bad]; [exact (False_rect _ Bad)|now elim Bad]|reflexivity]. }
  pose proof (SelectPoll.suspended_bytes _ _ _ _ _ _ _ Chain Same) as After.
  assert (Pending : forall h0, pending_result (fun t => exists p, active_frame w md outputs a base p next t) rc None
    (released (packet_bytes inner) h0 v)).
  { intro h0. split; [apply clear_bit; now rewrite released_reg by discriminate|]. intro h. exists parent.
    specialize (Restored h0). unfold released in *; destruct (packet_bytes inner >? 0).
    all: refine (restore_frame w md outputs a base s parent before lf cs m fuel rc pl rest v _ _ pd links
      s After _ _ Suspended (Z.le_refl _) eq_refl (fun _ _ => eq_refl) Plan Ctx Framed NZ Back _ _ Old _);
      [eapply (keep_nodes_metadata w base s v); [intros;split;reflexivity|exact Links|intros;reflexivity]|exact Limit|exact Mapped|intros; reflexivity|exists pl,rc; split; [exact Plan|]; split; [exact Ctx|]; now apply flags_body]. }
  split; [exact Step|].
  assert (Program : program_ok md ge) by (exact (conj Valid (conj Plain (conj Reads Env)))).
  assert (Roots : SelectRetained.resident w md c next v /\ SelectLocalState.live w md c next v).
  2: { destruct Roots as [Heap' Live]. constructor; try assumption.
  - destruct Path as (z & init & first & Neg & Begin & Reach). exists z,init,first. split; [exact Neg|].
    split; [exact Begin|eapply SelectLiveness.append_core; [exact Reach|now apply rt_step]].
  - eapply OpenReplay.open_replay_member; [exact Valid|exact Plain|exact Reads|exact Env|exact Member|exact Replay|
      now apply OpenLocated.located_core|apply Identity.persists_same; reflexivity|exact (proj1 Replay)|exact (proj1 (proj2 Replay))].
  - unfold ImageOrigin.backed,ImageOrigin.lent. now rewrite (proj1 (RootSaved.root _ _ _ _ Ready)).
  - exact (RootCarry.carry _ _ _ _ _ _ (proj1 (RootSaved.root _ _ _ _ Ready)) _ _ Ready Exit Writes).
  - intros _ _. exact Control.
  - right. split; [exact Suffix|]. split; [exact Control|].
    exists rc,(SelectImportLane.General (SelectResult.Plain None)),(packet_bytes inner).
    exact (conj Room (conj Window (or_introl Pending))). }
  pose proof Suspended as (Tail & _ & _ & _ & _ & TLS & Link & _).
    assert (Head : top_link s s = frame_link rc parent).
    { unfold top_link at 1. rewrite TLS. rewrite (frame_top _ _ _ (body_frame _ _ _ _ _ Body)),Framed in Link. exact Link. }
    refine (adapter_return_roots w md ge base c s parent v v rc pl pd [] lf cs m fuel _ (lc_frame l) K ro arrays links
      Valid Plain Reads Env Ready Path Step After Waiting Heap (fun _ _ => Slots) Free Saved Reserved Plan Ctx Framed _ Point Head
      (eq_trans (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Tail))) Thread) Apart eq_refl _ _ _ _).
    + intros n Class _ [].
    + intros; split; reflexivity.
    + intros; reflexivity.
    + exists (released (packet_bytes inner) (hs 0 0) v). split; [exact (body_frame _ _ _ _ _ (Restored _))|].
      split; [apply released_bytes|apply released_reg; discriminate].
    + intros _ Active. apply SelectRetained.at_cut.
      * exact (SelectForwardTrace.caller_cut_member _ _ _ _ _ _ _ _ _ Valid Plain Reads Env Member Path).
      * apply (proj1 (in_body w md c next v K ro (fun n => Point n None))). exact Active.
Qed.
Definition adapter_resume_void := adapter_resume_void_with false.
End File.

(** The machine pops the child's [[frame]] before the caller can reclaim
    its outgoing arguments. The adapter's return address remains in place. *)
Section File.
Context (w : SelectRuntime.world) (md : Syntax.module) (outputs : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines outputs)) (ge : genv).
Let lo := layout_of md.
From Backend Require SelectFramed SelectTrack.
From Backend Require BufferEntry.
Lemma export_void {result : FileCall.exit_contract} base c inner fr lf pd cs m fuel links u K ro arrays rc pc resume post :
  let s := call_machine inner in let outer := call_machine base in
  let l := mkLConfig fr ((lf,pd)::cs) m fuel in
  RootSaved.setup w md c base -> PacketRoot.backed c u -> chain md outer ((lf,pd)::cs) s u links ->
  callers_linked w outer s u -> SelectRuntime.word_at u (tls s) = limit s ->
  (stack outer + 8 <= tls s \/ tls s + 24 <= stack s) ->
  SelectRetained.retained_on w md c l u K ro arrays ->
  SelectRetained.waiting_all w md K m ro u ((lf,pd)::cs) links ->
  SelectMapLocal.return_map w K m (call_machine c) s u ->
  SelectRuntime.lock_state w (bytes u) (tls (call_machine c)) = SelectRuntime.released ->
  frame rc s u -> exit_area rc s u ->
  line_at a (caller_pc s) = Some resume ->
  (forall v, private_change outer u v -> adapter_returned_void w md base c inner l links v ->
    exists next, lreachable ge lo l next /\ post (Some (Resume resume)) next v) ->
  fragment result a inner ge lo post
    (rframe_pop rc ++ rsuccess rc Plan.Registers) pc l u.
Proof.
  intros s outer l Ready Back Chain Links Limit Apart Kept Waiting Slots Free Frame Area Addr Finish.
  eapply numeric_exit; [exact Frame|exact Area|exact Addr|].
  intros v Map Bytes Clear _ _ _ SP BP Top Saved. fold s in Bytes.
  pose proof (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Chain))) as TLS.
  assert (Private : private_change outer u v).
  { intros x Out. split; [apply Bytes; lia|now rewrite Map]. }
  assert (Same : forall x, stack s + 8 <= x < stack outer + 8 -> bytes v x = bytes u x)
    by (intros; apply Bytes; lia).
  apply Finish. exact Private.
  pose proof (ProviderRoot.private _ _ _ _ (RootSaved.root _ _ _ _ Ready) Private) as Public.
  assert (Pres : preservation w md c) by (apply ColdOrigin.source_preservation,ColdOrigin.source_entry;right;exact (RootSaved.ready _ _ _ _ Ready)).
  pose proof (private_metadata_by _ _ _ _ _ Pres Public) as Meta.
  split; [exact (conj eq_refl (conj SP (conj BP (conj Saved Top))))|]. split; [unfold PacketRoot.backed; now rewrite Map|].
  fold s outer.
  split; [rewrite <- Limit; apply read_at_agree; intros i I; cbn in I; apply Bytes; lia|].
  split; [refine (keep_nodes_metadata w base s u v Meta Links _); intros p o x C X;
    pose proof (proj1 (proj2 (Links _ _ C))); apply Bytes; lia|].
  split; [intros x H; rewrite Same by assumption; exact (suspended_stack _ _ _ _ _ _ _ _ Chain x H)|].
  split; [exact Clear|]. exists K,ro,arrays. split; [eapply SelectRetained.retained_change_by; eassumption|].
  split; [exact (SelectRetained.waiting_change _ _ _ _ _ _ _ _ _ _ _ _ Chain Waiting eq_refl (SelectRetained.same_rows _ _) Meta Same)|].
  split.
  - refine (SelectMapLocal.unlink_map _ _ _ _ _ _ _ Slots _ Meta Map Bytes).
    unfold top_link at 1. rewrite <- (proj1 (proj2 Slots)). exact Top.
  - exact (eq_trans (proj2 (entry_stable _ _ _ Pres _ _ _
      (SelectRetained.history_at _ _ _ _ _ _ _ _ Kept) Public)) Free).
Qed.
Context {E : OpenIR.effect} {result : FileCall.exit_contract} (Local : local_exit result)
  (route : routing a) (hs : nat -> nat -> havoc).
Theorem nested_with allow_locals base c inner lf cs m fuel rc resume parent before rest links f st b pc u K ro arrays rr :
  let s := call_machine inner in let pd := mkPending CVoid None in
  let fr := mkLFrame f st [] None (Exec b [] JRetVoid) in
  let l := mkLConfig fr ((lf,pd)::cs) m fuel in
  let lines := (rframe_pop rr ++ rsuccess rr Plan.Registers)%list in
  let inv := RootDelivery.indexed_with w md outputs a ge base allow_locals E route in
  forall test : PacketRoot.adapter c = true, inv c l pc u -> fn_ret f = RVoid ->
  saved_continuation md outputs a s (packet_bytes inner) lf cs m fuel rc (General (SelectResult.Plain None)) resume ->
  suspended md (call_machine base) cs parent before rest rc s s ->
  rc_framed rc = true -> frame_link rc parent <> 0 -> backed base before ->
  active_frame w md outputs a base parent (mkLConfig lf cs m fuel) before ->
  frame_ready (mkLConfig lf cs m fuel) -> chain md (call_machine base) ((lf,pd)::cs) s u links ->
  (stack (call_machine base) + 8 <= tls s \/ tls s + 24 <= stack s) ->
  saved_locals md c lf cs -> balance w allow_locals c lf cs m -> borrowed base inner ->
  callers_linked w (call_machine base) s u -> SelectRuntime.word_at u (tls s) = limit s ->
  retained_on w md c l u K ro arrays -> waiting_all w md K m ro u ((lf,pd)::cs) links ->
  return_map w K m (call_machine c) s u -> SelectRuntime.lock_state w (bytes u) (tls (call_machine c)) = SelectRuntime.released ->
  frame rr s u -> exit_area rr s u -> stays_on route lines -> lines <> [] -> placed_at (output_lines outputs) pc lines ->
  (forall i, (pc < i < pc + List.length lines)%nat -> cuts outputs md i = false) -> cuts outputs md resume = true ->
  RootDelivery.calls_with E w md outputs a route ge c result allow_locals (RootKind.Adapter base test) false l pc u.
Proof.
  intros s pd fr l lines inv Adapter [[Facts Out Label Program Path Replay Map Exit _ _ _ _ _] [Actual Account]] Ret Save Susp Framed NZ Before Old Control
    Chain Apart Saved Bank Borrow Links Limit Heap Waiting Slots Free Frame Area Stay NE Here Interior Cut.
  apply RootDelivery.adapter_with.
  pose proof (RootCarry.setup _ _ _ _ _ _ Adapter _ Facts Exit) as Start.
  pose proof Save as (_ & _ & _ & Site & _ & Address & _).
  pose proof (RootSaved.root _ _ _ _ Start) as Root.
  destruct (RootCarry.lookup _ _ _ _ _ _ (proj1 Root) _ Exit) as (apc & Addr & Lookup).
  unfold ImageOrigin.backed,ImageOrigin.lent in Map. rewrite (proj1 Root) in Map.
  assert (Run : fragment_with BufferEntry.owned result a c ge lo
    (fun dst next v => dst = Some (Resume resume) /\ rep outputs md inv c next resume v) lines pc l u).
  { eapply (RootSegment.adapter_fragment Local); [exact Root|rewrite Addr;exact Lookup|].
    eapply (nested_fragment Local); [exact Chain|exact Borrow|exact Address|].
    refine (export_void base c inner fr lf pd cs m fuel links u K ro arrays rr pc resume _ Start Map Chain Links Limit Apart
      Heap Waiting Slots Free Frame Area Address _).
    intros v Change Returned.
    assert (Initial : chain md (call_machine base) ((lf,pd)::cs) s s links).
    { eapply SelectPoll.suspended_bytes; [exact Chain|intros x X; symmetry; exact (suspended_stack _ _ _ _ _ _ _ _ Chain x X)]. }
    pose proof (adapter_resume_void_with w md outputs a ge hs allow_locals route base c inner lf cs m fuel rc resume parent before rest links f st b v
      Facts Program Start Out Label Path Replay Ret Save Susp Framed NZ Before Old Control Initial Apart Saved Bank Returned) as ResumeCut.
    destruct (ResumeCut u Exit (rt_step _ _ _ _ (RootSaved.spill _ _ _ _ _ _ Change))) as [Step Next].
    eexists. split; [apply rt_step;exact Step|]. split; [reflexivity|]. split; [exact Site|]. split; [exact Next|]. split; [|exact Account].
    destruct Actual as (z & init & first & Neg & Begin & Reach). exists z,init,first. split; [exact Neg|].
    split; [exact Begin|eapply rt_trans; [exact Reach|apply rt_step; now apply OpenLocated.located_core]]. }
  destruct lines; [contradiction|].
  refine (RootSegment.segment_local route c ge lo (cuts outputs md) (rep outputs md inv) _ _ l _ _ _ _ _ Stay (rt_refl _ _ _) Here eq_refl Interior Run).
  intros dst next v where' _ [-> State] To. change (where' = resume) in To. now subst.
Qed.
Definition nested := nested_with false.
End File.
