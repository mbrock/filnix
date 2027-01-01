(** Each call saves the state that its own return must restore. The
    younger frame inherits the thread and stack bounds, while the
    older frames keep their own register saves and return addresses. *)
From Backend Require BufferedPush BufferedPins FixedAnchor BufferedAccess.
From Backend Require Ledger.
From Backend Require BufferedBase BufferedSegment BufferedFrame FixedSender BufferedLoan BufferedScan BufferedSaved.
From Backend Require BufferedOrigin.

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
Context {how : BufferedOrigin.binding}.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv).
Let sy := Abi.module_symbols md.
Let lo := layout_of md.
Definition indexed base (E : OpenIR.effect) mode o l p v := BufferedBase.current w md os a how ge (BufferedBase.support w md os a mode) [] o base l p v /\ OpenLocated.open_reached E md ge o l /\ Ledger.account w (call_memory o) (lc_mem l).
Hypothesis Honest : SelectRuntime.honest w rt.
Lemma replay_steps c l next : program_ok md ge -> In (IFunc (call_function c)) md -> LocatedReplay.replay md ge c l ->
  local_path ge (layout_of md) [] l next -> LocatedReplay.replay md ge c next.
Proof.
  intros (V & P & R & Env0) M Replay Steps. revert Replay.
  induction Steps as [x y (Step & _ & Same & _)|x|x y z _ A _ B]; auto.
  intro Old. eapply OpenReplay.open_replay_member; [exact V|exact P|exact R|exact Env0|exact M|exact Old|
    now apply OpenLocated.located_core|now apply Identity.persists_same|rewrite Same;exact (proj1 Old)|rewrite Same;exact (proj1 (proj2 Old))].
Qed.
(** A direct call names a definition in the current file. We keep
    the resolved function so a suspended caller can identify its child
    even after the child has moved past the entry label. *)
Definition resolved x := match action x with
  | Instruction _ _ _ op => match decode_scalar op with
    | Some (_,_,name,_,_) => match find_direct name md with
      | Some (Semantics.Defined g) => Some g
      | _ => None end
    | None => None end
  | _ => None end.

Definition origin f g := exists x, In x (items md) /\ fn x = f /\ resolved x = Some g.

(** The machine pushes the same frame for both kinds of adapter. The
    caller supplies the execution history that justifies its live slots
    and extends its own replay when the child starts. *)
Definition launch base c l u (post : function_call -> lconfig -> nat -> machine -> Prop) :=
  program_ok md ge /\ BufferedAccess.setup w md c base /\
  (exists pc, caller_pc (call_machine base) = address_of a pc /\ line_at a (address_of a pc) = Some pc) /\
  FixedSender.backed c u /\ body_history md l /\ SelectRetained.resident w md c l u /\
  SelectLocalState.live w md c l u /\ balance w true c (lc_frame l) (lc_callers l) (lc_mem l) /\
  forall mid next p v, local_path ge lo [] l mid -> lstep ge lo mid next -> lc_mem next = lc_mem mid ->
    lc_mem next = lc_mem l -> lc_callers next <> [] -> private_change (call_machine base) u v ->
    (forall x, stack (call_machine base) <= x -> bytes v x = bytes u x) ->
    FixedSender.backed c v -> item_start os md p -> phase w md os a base next p v ->
    SelectRetained.resident w md c next v -> SelectLocalState.live w md c next v ->
    balance w true c (lc_frame next) (lc_callers next) (lc_mem next) ->
    (lc_callers l = [] -> exists lf pd pl rc, lc_callers next = [(lf,pd)] /\ lf_fn lf = lf_fn (lc_frame l) /\
      Abi.lower_function sy (lf_fn lf) = Some pl /\ allocated_context sy (lf_fn lf) pl = Some rc /\
      variadic_func (lf_fn (lc_frame next)) = false /\
      origin (lf_fn lf) (lf_fn (lc_frame next)) /\
      BufferedAccess.level next v + 8 + stack_bytes (stack_words (lf_fn (lc_frame next))) = at_slot (call_machine base) (depth rc)) ->
    post c next p v.

Lemma ordinary base c l pc u route : BufferedOrigin.buffered c = true -> indexed base OutsideStep route c l pc u ->
  launch base c l u (indexed base OutsideStep route).
Proof.
  intros Test [[Facts Outside Origin Program Path Replay Back Exit _ _ Roots Live Bank] [Actual Account]].
  pose proof Program as (V & P & R & Env).
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ Test Facts Exit) as Setup.
  pose proof (BufferedBase.member _ _ _ (BufferedBase.public _ _ _ _ Setup)) as M.
  refine (conj Program (conj (BufferedAccess.prepared _ _ _ _ Setup)
    (conj (BufferedBase.lookup _ _ _ _ how _ _ _ Exit) (conj Back (conj (reached_body _ _ _ _ V P R Env M Path)
      (conj Roots (conj Live (conj Bank _)))))))).
  intros mid next p v Prefix Step Same Mem Nonempty Change _ Map Start Phase New Local Budget _.
  assert (Run : lreachable ge lo l next) by (eapply rt_trans; [exact (local_run _ _ _ _ _ Prefix)|now apply rt_step]).
  split.
  - constructor; try assumption.
    + destruct Path as (z & init0 & fst0 & N & Begin & Steps). exists z,init0,fst0. split; [exact N|].
      split; [exact Begin|eapply append_core; eassumption].
    + pose proof (replay_steps c l _ Program M Replay Prefix) as Old.
      eapply OpenReplay.open_replay_member; [exact V|exact P|exact R|exact Env|exact M|exact Old|now apply OpenLocated.located_core|
        apply Identity.persists_same; now rewrite Same|rewrite Same;exact (proj1 Old)|rewrite Same;exact (proj1 (proj2 Old))].
    + exact (BufferedBase.carry _ _ _ _ how _ _ _ _ Test Facts Exit (rt_step _ _ _ _ (BufferedSaved.spill _ _ _ _ _ _ Change))).
    + contradiction.
    + left. now split.
  - split; [|now rewrite Mem]. destruct Actual as (z & init0 & fst0 & N & Begin & Steps).
    exists z,init0,fst0. split; [exact N|]. split; [exact Begin|]. eapply rt_trans; [exact Steps|now apply OpenLocated.lift_run].
Qed.

(** A fixed child can suspend an allocating caller once the caller has
    finished its declarations. The public adapter owns no such objects. *)
Theorem invoke_segment_with {result : FileCall.exit_contract} (LocalExit : SelectCall.local_exit result) (route : routing a) base c s u pc f st locals b lead rest j cs m fuel pl rc d name sig args xs zs
    g first bs init dst post :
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
  launch base c l u post ->
  active_frame w md os a base s l u -> fuel < 0 -> Fuse.prepared_insts lead = [] ->
  In (IFunc f) md -> SelectSuspended.call_suffix lf -> Abi.lower_function sy f = Some pl ->
  allocated_context sy f pl = Some rc -> rc_framed rc = true -> depth rc mod 16 = 0 ->
  (local_objects (call_function c) = [] \/ call_function base = call_function c) ->
  SelectLocalState.done_at lf -> local_home pm rc d ->
  SelectMixed.mixed rc s u (view pm st)
    (fun lw cap => forall K ro, SelectRetained.active_demands w md c l u K ro -> SelectRuntime.home_lower w K m ro u lw cap)
    args xs zs ->
  supported private ws ->
  ((List.length zs <= 4)%nat \/ private = SelectWire.direct_mode md g) ->
  0 <= pop <= stack_slack - 16 ->
  find_fn ge name = Some (Semantics.Defined g) -> origin f g ->
  fn_ret g = type_of rc d -> map fst (fn_params g) = map arg_class args -> fn_blocks g = first::bs -> variadic_func g = false ->
  (forall p r, Abi.lower_function sy g = Some p -> allocated_context sy g p = Some r -> depth r + 8 <= stack u - pop - 8) ->
  (forall entry, packet_at g xs (SelectWire.direct_args md g) entry ->
    loaded (lo_place lo g) (bindings g xs) (init entry)) ->
  label_pc (output_lines os) target = Some dst -> cuts os md dst = true ->
  resume_suffix md os resume -> channel_window md os lf cs rc (channels_of d) pop resume ->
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
    (rep os md post) c false l pc u.
Proof.
  intros outer pm res private target call pt l lf callers ws pop resume lines Stay (Program & Ready & (apc & Addr & Lookup0) & Back & Path & Roots & Live & Bank & ResumeAt) State Neg Skip
    Member Suffix Plan Ctx Framed Depth LimitLocals Done Result Given Types Mode Room Find Origin Ret Params Blocks Fixed Reserve Load Label Cut
    Resume Window Site Len Here Inside Nested Seed (x & Item & Start & Kind & Fn & Listed & Shim).
  pose proof Program as (Valid & Plain & Reads & Env).
  assert (Target : forall p r, Abi.lower_function sy g = Some p -> allocated_context sy g p = Some r -> SelectRuntime.local_target g r = true).
  { destruct (local_objects g) eqn:Obj; [intros; unfold SelectRuntime.local_target; now rewrite Obj|].
    destruct (Nested ltac:(discriminate)) as [[Var|[_ [_ Paid]]] _]; [congruence|exact Paid]. }
  assert (Complete : saved_locals md base lf cs).
  { split; [exact Done|]. intro Has. destruct (Live Has) as (Kind0 & Origin0 & _). split; [|exact Kind0].
    destruct Origin0 as [Same|N]; [|now right]. destruct LimitLocals as [No|Equal]; [exfalso; apply Has; now rewrite <- Same in No|left; rewrite Equal; exact Same]. }
  assert (Alive : SelectLocalState.done_at (lc_frame l)).
  { split; [exact (proj1 Done)|]. change (SelectLocalPrefix.declarations (lead ++ call::rest) = []).
    rewrite (skip_declarations _ _ Skip). exact (proj2 Done). }
  pose proof (BufferedAccess.private_root _ _ _ _ Ready) as RootFrame.
  pose proof (proj1 RootFrame) as Below. fold outer in Below.
  destruct RootFrame as (_ & _ & TLS & Lim & _). fold outer in TLS,Lim.
  destruct (BufferedAccess.limits _ _ _ (BufferedAccess.public _ _ _ _ Ready)) as (LowerBound & Apart0 & _).
  pose proof State as [(p & q & P & Q & Body) _ Area _ [ls [Chain Count]] _ Cont Align Limit _].
  change (Abi.lower_function sy f = Some p) in P. rewrite Plan in P. injection P as <-.
  change (allocated_context sy f pl = Some q) in Q. rewrite Ctx in Q. injection Q as <-.
  specialize (Area _ _ Plan Ctx). pose proof (body_frame _ _ _ _ _ Body) as Frame.
  destruct (BufferedPush.call_space_access _ _ _ _ _ _ _ _ _ Ready Back Chain Frame Area Framed Align Depth)
    as (Range & Floor & Aligned & RootPush & Apart & NZ & Sep & off & Slot & Fits & Low & Bot & Pos & Access).
  assert (Bound : (resume < List.length (output_lines os))%nat).
  { destruct Window as [At _]. unfold release in At. destruct (pop >? 0),d as [[]|p n| ]; specialize (At 0%nat _ eq_refl); rewrite Nat.add_0_r in At;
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
  { intros. apply (BufferedScan.stack_word_access _ _ _ _ _ (BufferedAccess.public _ _ _ _ Ready) Back); lia. }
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
  { eapply (BufferedSegment.adapter_fragment LocalExit); [exact (BufferedAccess.private_root _ _ _ _ Ready)|rewrite Addr;exact Lookup0|].
    destruct Borrow as [->|[Borrow [at' Local]]]; [exact Run|]. rewrite Eq in Chain,Local.
    eapply (nested_fragment LocalExit); [exact Chain|exact Borrow|exact Local|exact Run]. }
  destruct lines; [unfold resume,SelectCall.continuation in Len; destruct private; cbn in Len; lia|].
  refine (segment_local route c ge lo (cuts os md) (rep os md post) _ resume l _ _ _ _ _
    Stay (rt_refl _ _ _) Here (eq_sym Len) Inside Outer).
  intros dest next entry where' Reach (-> & -> & Address & SP & Base & Map & Bytes & [Saved Child] & Pair) To.
  assert (Landing : line_at a (caller_pc entry) = Some resume) by (rewrite Address; exact Lookup).
  change (label_pc (output_lines os) target = Some where') in To. rewrite Label in To. injection To as <-.
  rewrite Framed in Child. split; [exact Cut|]. split.
  { exists x. refine (conj Item (conj Fn (conj Listed _))). unfold matches.
    destruct Kind as [K|K]; rewrite K; split; [exact Start|exists first,bs; now rewrite <- Fn|exact Start|exists first,bs; now rewrite <- Fn]. }
  fold ws pop in SP,Bytes.
  assert (Args : packet_at g xs (SelectWire.direct_args md g) entry).
  { intros env Init. exact (packet_pair _ _ _ _ (Pair env Init)). }
  assert (Back' : FixedSender.backed c entry) by (intros p H; rewrite Map; now apply Back).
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
  pose proof (BufferedPush.push_live_body w md ge base c f st locals b lead rest j cs m fuel res None call g first bs (init entry)
    pl rc s u ls entry entry Done Framed (fun _ => conj Live Alive) (Single.call_defs _ _ _) Valid Plain Reads Env Ready Path Roots Skip Blocks Plan Ctx Body Chain (ex_intro _ rt Count)
    Saved eq_refl Child Map Change (fun p P _ => Same p P) (ex_intro _ os (ex_intro _ rt (ex_intro _ a
      (conj (SelectRuntime.linked_origins _ _ Honest) (conj Back (conj Member State)))))) Incoming) as NextRoots.
  assert (Packet : packet_bytes (mkFunctionCall target g xs m entry) = pop).
  { change (stack_bytes (stack_words g) = pop). unfold stack_words,typed_locations.
    now rewrite (SelectMixed.mixed_classes _ _ _ _ _ _ _ _ _ Given Params). }
  assert (Arrive : incoming_frame w md os a base (mkFunctionCall target g xs m entry) callers fuel).
  2: { refine (ResumeAt _ (entry_state g (init entry) first callers m fuel) dst entry
        (local_locations ge lo [] f st locals cs b lead (call::rest) j m fuel Skip)
        _ eq_refl eq_refl ltac:(discriminate) Change _ Back' (ex_intro _ x (conj Item Start)) _ NextRoots _ _ _).
    - eapply SelectCall.suspend with (g:=g) (xs:=xs)
        (fr:=Semantics.mkFrame g (bindings g xs) (SelectLocalStart.pending g) None (Enter (b_label first) None));
        [|exact Find|exact (SelectCall.packet_frame_at _ _ _ _ Size Blocks Fixed)|exact (Load entry Args)].
      exact (SelectMixed.mixed_values _ _ _ _ _ _ _ _ ge Given).
    - intros p Above. exact (Same p (Z.le_trans _ _ _ High Above)).
    - unfold entry_state. refine (arriving w md os a base (mkFunctionCall target g xs m entry)
        (Semantics.mkFrame g (bindings g xs) (SelectLocalStart.pending g) None (Enter (b_label first) None))
        (init entry) callers fuel dst entry (SelectCall.packet_frame_at _ _ _ _ Size Blocks Fixed) (Load entry Args) (Seed entry) Arrive _).
      exists x. split; [exact Item|]. split; [exact Start|]. destruct Kind as [K|K]; rewrite K.
      + split; [reflexivity|]. intro H. right. split; [discriminate|exact (Shim K H)].
      + unfold SelectInstall.before_setup,SelectEntry.same_base. repeat split; reflexivity.
    - intros Has. destruct (Nested Has) as [Kind0 N]. split; [intros; exact Kind0|]. split; [now right|discriminate].
    - apply SelectReserved.extend. exact Bank.
    - intro Nil. change (cs = []) in Nil. subst cs. exists lf,(mkPending res None),pl,rc.
      split; [reflexivity|]. split; [reflexivity|]. split; [exact Plan|]. split; [exact Ctx|]. split; [exact Fixed|].
      split; [exact Origin|].
      change (s = call_machine base) in Cont. change (stack_bytes (stack_words g) = pop) in Packet.
      change (stack entry + 8 + stack_bytes (stack_words g) = at_slot (call_machine base) (depth rc)).
      rewrite <- Cont,Packet,SP,(proj1 (proj2 Frame)). lia. }
  destruct NextRoots as (K & ro & arrays & Heap & _).
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Saved)))))) as Thread.
  assert (Slots : forall i, In (LocStack i) (inputs g) -> 0 <= i /\ 8*i + 8 <= pop).
  { unfold inputs,typed_locations. rewrite (SelectMixed.mixed_classes _ _ _ _ _ _ _ _ _ Given Params). exact Indices. }
  pose proof (proj1 (proj2 (chain_bounds _ _ _ _ _ _ Child))) as EntryLimit. fold outer in EntryLimit.
  refine (BufferedPush.push_snapshot_access w md os a Valid Honest c base f st locals b rest j cs m fuel pl rc s u ls entry d resume pt target g xs Ready (BufferedPins.backing_access _ _ _ _ Ready _ Back) Neg State
    (SelectRetained.metadata_at _ _ _ _ _ _ _ _ Heap) Change Same ltac:(fold outer; lia) ltac:(lia) Align' (or_introl Ret) Size _ _ _ Args
    Chain Count Saved Child Framed NZ Member Suffix Plan Ctx Complete Result Resume _ Site Landing _ _ Fixed Target).
  - right. intros i At. specialize (Slots i At). cbn [call_machine]. fold outer. lia.
  - intros i At. exact (proj1 (Slots i At)).
  - intros p r Lower Alloc. specialize (Reserve _ _ Lower Alloc). lia.
  - now rewrite Packet.
  - now rewrite Packet.
  - rewrite Packet. lia.
Qed.

End Call.
