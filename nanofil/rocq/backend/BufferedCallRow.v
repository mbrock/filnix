(** The adapter supplies arguments for the public function, but a call
    in its body reads the private machine. We use the public execution
    to type each argument and the active frame to find its value. *)
From Backend Require BufferedInvoke BufferedEntryFunction BufferedLet BufferedAccess.
From Backend Require SelectContext.
From Backend Require BufferedBase BufferedSegment BufferedFrame FixedSender BufferedLoan BufferedScan BufferedSaved.
From Backend Require BufferedOrigin.
From Stdlib Require Import List Bool String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64Labels
  Amd64AuditInterface Amd64AuditOperand Amd64AuditWorld Amd64AuditCompiler Amd64Survives Amd64StaticUsesLines
  Amd64Compiled Amd64File Amd64EmitSetup Amd64FlightAdd Amd64AuditDecode Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile
  SelectLayout SelectEdges SelectFragment SelectCopy SelectMoves SelectJump SelectReturn SelectEntry SelectDriver SelectInv SelectWindows.
From Backend Require Import SelectInstall SelectHomes SelectWire Amd64NativeHeap.
From Backend Require Import SelectEndLocals SelectTrack SelectRouting.
From Backend Require SelectFileExit SelectScope SelectBridge.
From Backend Require Import SelectInvoke SelectCallee SelectDirect SelectReservation SelectImportLane.
From Backend Require SelectTransmit SelectMixed SelectMixedCaller SelectDirectPacket SelectDirectSend SelectMixedWire.
From Backend Require Import SelectFamilies SelectLiveness.
From Backend Require RootLocalReturn RootDelivery RootReturn RootKind RootCarry RootSaved PacketRoot SelectLocalState SelectCallRoots SelectLocalPrefix.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Section Calls.
Context {how : BufferedOrigin.binding}.
Context {OutsideStep : OpenIR.effect} (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv).
Let sy := Abi.module_symbols md.
Let lo := layout_of md.
Lemma packet_at_call x c base s st locals cs b lead call rest m fuel u args :
  let l := at_inst (fn x) st locals cs (b_label b) (lead ++ call::rest) (b_jump b) m fuel in
  let next := at_inst (fn x) st locals cs (b_label b) (call::rest) (b_jump b) m fuel in
  let roots := fun lw cap => forall K ro, SelectRetained.active_demands w md c l u K ro ->
      SelectRuntime.home_lower w K m ro u lw cap in
  In x (items md) -> located_operands lo next -> active_frame w md os a base s l u ->
  forallb (mixed_argument x) args = true ->
  incl (Validate.value_temps (map Validate.arg_value args)) (Validate.inst_uses call) ->
  (forall K ro, SelectRetained.active_demands w md c l u K ro -> SelectRetained.active_demands w md c next u K ro) ->
  exists xs zs, SelectMixed.mixed
    (context x) s u (view (lo_place lo (fn x)) st) roots args xs zs.
Proof.
  intros l next roots X Typed State Input Uses Keep. unfold l in State. unfold next in Typed.
  set (rc := context x).
  assert (Packet : forall more, incl more args -> forallb (mixed_argument x) more = true ->
    exists xs zs, SelectMixed.mixed rc s u (view (lo_place lo (fn x)) st) roots more xs zs).
  { induction more as [|[k src] tail IH]; intros Sub Check; [do 2 eexists; constructor|].
    cbn [forallb] in Check. apply andb_true_iff in Check as [OkArg OkTail].
    destruct (IH ltac:(intros arg' InArg; apply Sub; now right) OkTail) as (ys & words & RestArgs).
    assert (Used : forall n, src = Tmp n -> In n (Validate.inst_uses call)).
    { intros n ->. apply Uses.
      apply in_flat_map. exists (Tmp n). split; [apply in_map_iff; exists (Arg k (Tmp n)); split; [reflexivity|apply Sub; now left]|now left]. }
    destruct (class_eqb k P) eqn:IsPtr.
    { apply Interval.class_eqb_true in IsPtr. subst k.
      destruct (pair_at w md true false x s st locals cs (b_label b) (call::rest) (b_jump b) m fuel u src X OkArg
        (here _ _ _ _ _ _ _ _ State) Typed Used)
        as (addr & lw & cap & Pair & Value & Wide & Root).
      assert (Live : roots lw cap) by (intros K ro Active; apply Root; now apply Keep).
      do 2 eexists. eapply SelectMixed.pointer; eassumption. }
    assert (Width : exists half, class_half k = Some half /\ integer_source x k src = true).
    { destruct k; try discriminate. all: eexists; split; [reflexivity|].
      all: try exact OkArg; apply orb_true_iff; now left. }
    destruct Width as (half & Width & Checked).
    assert (Read : exists z, input_word half rc s u (view (lo_place lo (fn x)) st) src z).
    { destruct (class_eqb k W) eqn:Short.
      - apply Interval.class_eqb_true in Short. subst k. injection Width as <-.
        exact (integer_at md x s st locals cs (b_label b) (call::rest) (b_jump b) m fuel u true src X Checked
          (fun n k off InT Where => free_slot w md os a _ _ _ _ _ _ _ _ X State eq_refl InT (or_introl (eq_sym Where)))
          Used (here _ _ _ _ _ _ _ _ State) Typed).
      - unfold integer_source in Checked. rewrite Short,andb_false_l,orb_false_r in Checked.
        exact (scalar_at md x s st locals cs (b_label b) (call::rest) (b_jump b) m fuel u half k src Width X Checked
          (fun n off _ InT Where => free_slot w md os a _ _ _ _ _ _ _ _ X State eq_refl InT (or_introl (eq_sym Where)))
          Used (here _ _ _ _ _ _ _ _ State) Typed). }
    destruct Read as [z Word].
    do 2 eexists. eapply SelectMixed.scalar; [exact Width|exact Word|exact RestArgs]. }
  exact (Packet args (incl_refl _) Input).
Qed.
(** A wide packet already checks the stack space for the child. A
    register-only call still needs room for the return address and
    saved frame pointer before the child can check its stack limit. *)
Definition call_space x := match action x with
  | Instruction _ _ _ op => match decode_scalar op with
    | Some (_,_,name,_,args) =>
        if Nat.ltb 4 (List.length (Abi.fast_args args)) then true else
        match find_direct name md with
        | Some (Semantics.Defined g) => match Abi.lower_function sy g with
          | Some pl => match allocated_context sy g pl with
            | Some ctx => depth ctx + 16 <=? stack_slack
            | None => false end
          | None => false end
        | _ => false end
    | None => false end
  | _ => false end.

Theorem call_body {result : FileCall.exit_contract} (LocalExit : SelectCall.local_exit result)
    (route : routing a) : SelectRuntime.honest w rt -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true ->
  (forall i f pl rc act, In (Item i f pl rc act) (items md) -> (act = Entry \/ act = PrivateEntry) ->
    variadic_func f = false -> entry_ok f pl rc = true) ->
  forall x c l pc u base after, fam_call_for true md x = true -> site os md x l pc ->
  item_start os md pc -> BufferedInvoke.launch w md os a ge base c l u after ->
  phase w md os a base l pc u -> (local_objects (call_function c) = [] \/ call_function base = call_function c) ->
  (call_space x = true \/ forall g spec, In (IFunc g) md -> function_interface (Abi.module_symbols md) g = Some spec ->
    Amd64AuditWorld.stack_depth (bounds spec) <= limit (call_machine c)) ->
  (forall next, local_path ge lo [] l next -> located_operands lo next) ->
  stays_on route (emitted x) ->
  run_by route (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo (cuts os md)
    (rep os md after) c false l pc u.
Proof.
  intros Honest Built Unique Checks x c l pc u base after Ok (X & Fn & List & Match) AtStart Inv Phase NoRoot SpaceAt Typed Stay.
  pose proof Inv as (Program & Setup & _ & _ & Path & _).
  pose proof (BufferedAccess.public _ _ _ _ Setup) as Ready.
  unfold fam_call_for in Ok. destruct (action x) as [| |ord eb off op| |] eqn:Act; try discriminate.
  destruct (decode_scalar op) as [[[[[idx d] name] sig] args]|] eqn:Dec; [|discriminate].
  unfold call_space in SpaceAt. rewrite Act,Dec in SpaceAt.
  pose proof Dec as Decode.
  apply decode_spec in Dec. subst op. set (op := scalar_op idx d name sig args) in *.
  destruct (nth_error _ _) as [b|] eqn:B; [|discriminate].
  rewrite !andb_true_iff,Z.eqb_eq in Ok. destruct Ok as [[[[[[[Eligible Linked] Depth] Dest] Input] Support] Source] Callee].
  apply SelectDirectPacket.supports_ok in Support.
  pose proof (local_destination_spec _ _ Dest) as Home.
  set (rc := context x) in *.
  set (private := private_callee rc name) in *.
  set (target := if private then private_label (name_text name) else impl_symbol sig (name_text name)) in *.
  set (invoke := SelectCall.direct_lines rc private (Abi.fast_args args) target).
  assert (Code : emitted x = invoke ++ rfast_result rc Plan.Registers (channels_of d)).
  { unfold emitted. rewrite Act. unfold invoke,target,private,SelectCall.direct_lines,op,scalar_op,named_op.
    cbn [reinst_lines rpinst_lines flat_map raction_lines app]. fold rc. destruct (private_callee rc name); now rewrite ?app_nil_r. }
  unfold matches in Match. rewrite Act in Match.
  destruct Phase as [inner fr st cs fuel pc u Fr _ _ _ _|l pc u Control [s State] Start|l pc u caller dest Resume [Frame (pop & Room & Window & Pending)] _|].
  4: { contradiction. }
  { unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks (call_function inner)); [discriminate|].
    injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _). }
  2: { destruct AtStart as (y & Y & Eq). rewrite Eq in Resume. now elim (fresh_cut md os Built y Y). }
  destruct l as [[f st locals doom pt] cs m fuel]. destruct Control as (Doom & Local & Neg & _).
  cbn [lc_frame lf_fn lf_locals lf_doomed lf_at] in Fn,Match,Doom,Local. subst f doom.
  destruct pt as [|label [pred|]|]; try contradiction. destruct Match as [[-> At]|[Bad _]]; [|now elim (scalar_start os md x pc invoke d Built X Start Code)].
  pose proof (instruction_position os _ _ _ _ _ _ Act At) as Pos.
  destruct At as (block & pre & group & post & Block & E & Align & Prefix & Pick & Point & _).
  rewrite B in Block. injection Block as <-.
  destruct (call_source _ _ _ _ _ _ _ _ Align Prefix Pick eq_refl) as (lead & i & trail & Src & Skip & Trail & Tail).
  destruct (source_spec _ _ _ _ Source) as (rest & Orig & Head). rewrite Orig in Tail. injection Tail as Step Rest.
  pose proof Head as Real. rewrite Rest in Head. apply no_prefix in Head; [subst trail|exact Trail]. cbn [app] in Rest. subst i.
  rewrite Src,<- app_assoc in Point. cbn [app] in Point. rewrite <- Rest in Point. injection Point as -> -> ->.
  pose proof Program as (Valid & Plain & Reads & Env).
  destruct (item_facts _ _ X) as (Member & _ & Plan & Ctx & _). apply nth_error_In in Member.
  set (call := Call (binding_of rc d) (Global name) args) in *.
  pose proof (local_locations ge lo [] (fn x) st locals cs (b_label b) lead (call::rest) (b_jump b) m fuel Skip) as Loc.
  destruct (carry_path_body _ _ _ _ _ Valid Plain Reads Env Path Loc) as (AtCall & SameFn & Keep).
  destruct (packet_at_call x c base s st locals cs b lead call rest m fuel u args X
    (Typed _ Loc) State Input (incl_refl _)
    ltac:(intros K ro Active n ptr Class Need Free Read z Slot;
      destruct (Keep n Need Class Free z Slot) as [Prev Same];
      exact (Active n ptr Class Prev Free Read z Slot)))
    as (xs & zs & Given).
  destruct (SelectMixed.mixed_size _ _ _ _ _ _ _ _ Given) as [Count Length].
  unfold invoke in Code. clear invoke. rewrite SelectDirectSend.send_lines,<- app_assoc in Code by exact Support.
  set (invoke := SelectDirectSend.direct_send rc private (Abi.fast_args args) target) in *.
  set (pop := reservation (Abi.fast_args args)) in *.
  destruct (target_spec _ _ _ _ _ _ Callee) as (g & pl & ctx & Find & Simple & NonVar & Empty & Lower & Alloc & Params & Ret & Label & PacketTest).
  assert (Origin : BufferedInvoke.origin md (fn x) g).
  { exists x. split; [exact X|]. split; [reflexivity|]. unfold BufferedInvoke.resolved. now rewrite Act,Decode,Find. }
  destruct (body_target os md ge _ _ _ _ (proj1 Env) Built Unique Find Simple Lower Alloc)
    as (Found & j & Y & Listed & Target & EntryAt & Boundary).
  set (body := Item j g pl ctx (if has_private_entry (entry_plan g pl) then PrivateEntry else SelectDriver.Entry)) in *.
  rewrite Label in Target.
  destruct (exit_link _ _ _ (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) Linked) as (_ & q & Slot & _).
  destruct (scalar_resume os md x rc private target _ d q (Abi.fast_args args) (SelectDirectSend.direct_setup rc private (Abi.fast_args args))
    (ltac:(unfold SelectDirectSend.direct_setup; destruct (SelectDirectPacket.extra_moves private (Abi.fast_args args)); [apply setup_free|apply mixed_free])) Slot Target Code) as [Len Returns].
  fold (SelectDirectSend.direct_send rc private (Abi.fast_args args) target) invoke in Len.
  rewrite EntryAt in Returns.
  rewrite Len in Returns. pose proof (position_lines _ _ _ _ _ List _ _ _ Pos) as Placed.
  rewrite Rest in Real.
  destruct (call_window os md x ord eb b pre group post off op d invoke [] st locals cs pop Built X List Act B E Align Prefix Pick Real
    ltac:(now rewrite app_nil_r) (or_introl eq_refl) ltac:(rewrite Returns; now left)
    ltac:(rewrite Returns; intros j' [<-|[]]; now left) Placed)
    as (Here & Inside & Suffix & Window & Site).
  rewrite <- Rest in Window,Site. fold invoke in Len. rewrite <- Len in Inside,Suffix,Window,Site.
  assert (Older : SelectSuspended.call_suffix (mkLFrame (fn x) st locals None (Exec (b_label b) rest (b_jump b)))).
  { exists b,(flat_map source pre ++ lead),call,rest. split; [now apply nth_error_In in B|]. split; [|now split].
    rewrite (proj1 (proj2 (proj2 Align))),flat_map_app. cbn [flat_map]. rewrite Src,<- !app_assoc. cbn [app]. now rewrite Rest. }
  assert (Pm : lo_place lo (fn x) = placement_of x).
  { change (function_placement sy (fn x) = placement_of x). unfold function_placement,sy. now rewrite Plan,Ctx. }
  rewrite <- Pm in Home.
  assert (InCall : In call (b_insts b)).
  { rewrite (proj1 (proj2 (proj2 Align))),flat_map_app. cbn [flat_map]. rewrite Src,<- !app_assoc.
    cbn [app]. apply in_or_app. right. apply in_or_app. right. now left. }
  pose proof (Checks _ _ _ _ _ Y ltac:(destruct (has_private_entry _); auto) NonVar) as Ok.
  destruct (entry_spec _ _ _ Ok) as (first & bs & im & Blocks & _ & _ & Protocol & _ & Fixed & _ & _ & _ & _ & Image & Saves & TargetOrigin & TargetSlots & Inputs).
  assert (Floor : limit (call_machine c) <= stack u).
  { destruct (BufferedAccess.private_root _ _ _ _ Setup) as (_ & _ & _ & Lim & _).
    rewrite <- Lim,<- (proj2 (bounds_at _ _ _ _ _ _ _ _ State)).
    destruct (here _ _ _ _ _ _ _ _ State) as (p & r & P & R & StateBody).
    pose proof (area _ _ _ _ _ _ _ _ State _ _ P R) as Area.
    rewrite (proj1 (proj2 (body_frame _ _ _ _ _ StateBody))). exact (exit_limit _ _ _ Area). }
  destruct (SelectMixedWire.wire_layout (Abi.fast_args args)) as (_ & _ & _ & Nonneg & Slots). fold pop in Nonneg,Slots.
  assert (TargetFacts : ((List.length zs <= 4)%nat \/ private = direct_mode md g) /\
    0 <= pop <= stack_slack - 16 /\ depth ctx + 8 <= stack u - pop - 8 /\
    exists image, direct_image g pl ctx = Some image /\ direct_check md g pl ctx image = true).
  { destruct (packet_target_spec _ _ _ _ _ _ PacketTest) as [[Short Shim]|(Mode & Bound & Direct)].
    - assert (Zero : pop = 0) by now apply SelectDirectPacket.short_packet.
      split; [left; lia|]. split; [unfold stack_slack; lia|]. split.
      + destruct SpaceAt as [Room|SpaceAt].
        { destruct (Nat.ltb _ _) eqn:Wide; [apply Nat.ltb_lt in Wide; lia|].
          unfold sy in Room. rewrite Find,Lower,Alloc in Room. apply Z.leb_le in Room.
          pose proof (proj1 (BufferedAccess.limits _ _ _ Ready)) as Low. lia. }
        pose proof (SpaceAt g (from_plan pl (rc_cx ctx))
          (Steps.find_direct_in _ _ _ Find) ltac:(unfold function_interface,selected_emitter; now rewrite Lower,Protocol,Alloc)) as Space.
        change (depth ctx + 8 + 16 <= limit (call_machine c)) in Space. lia.
      + assert (NoStack : forall i, ~ In (LocStack i) (inputs g)).
        { unfold inputs,typed_locations. rewrite (SelectMixed.mixed_classes _ _ _ _ _ _ _ _ _ Given Params).
          intros i Bad. specialize (Slots i Bad). lia. }
        destruct (register_direct rt md (mkFunctionCall target g xs m u) (bindings g xs) pl ctx im Fixed NoStack Lower Alloc Shim Image Saves TargetOrigin TargetSlots Inputs)
          as (p & r & image & P & R & I & Check & _). cbn [call_function] in P,R,I,Check.
        rewrite Lower in P. injection P as <-. rewrite Alloc in R. injection R as <-. now exists image.
    - fold pop in Bound. split; [right; unfold direct_mode; now rewrite Lower|]. split; [lia|].
      pose proof (proj1 (BufferedAccess.limits _ _ _ Ready)) as Low. split; [lia|exact Direct]. }
  destruct TargetFacts as (Mode & Room & Space & image & Direct & Check).
  assert (Reserve : forall p r, Abi.lower_function sy g = Some p -> allocated_context sy g p = Some r ->
    depth r + 8 <= stack u - pop - 8).
  { intros p r L A. unfold sy in L,A. rewrite Lower in L. injection L as <-. rewrite Alloc in A. now injection A as <-. }
  assert (Size : List.length xs = List.length (fn_params g)).
  { apply (f_equal (@List.length class)) in Params. rewrite !length_map in Params. lia. }
  set (inner := fun v => mkFunctionCall target g xs m v).
  set (init := fun v => seed rt (inner v) image (allocated_placement g pl ctx) (direct_args md g) (bindings g xs)).
  assert (Load : forall v, SelectCall.packet_at g xs (direct_args md g) v ->
    loaded (lo_place lo g) (bindings g xs) (init v)).
  { intros v Args. set (env := World v m (fun _ => false) (fun _ => CNone)).
    pose proof (Args env eq_refl) as Pair.
    change (loaded (function_placement sy g) (bindings g xs) (init v)).
    unfold function_placement,sy. rewrite Lower,Alloc. unfold direct_check in Check. rewrite !andb_true_iff in Check.
    exact (seed_loaded rt (inner v) image _ _ _ env (CallBounds (depth ctx + 24) (RSI :: RAX :: incoming_registers pl))
      eq_refl _ Pair (proj2 (proj2 (proj2 Check)))). }
  set (saved := mkLFrame (fn x) st locals None (Exec (b_label b) rest (b_jump b))).
  assert (SavedLocal : SelectLocalState.done_at saved).
  {
    - apply orb_true_iff in Eligible as [NoneHere|Done].
      + unfold no_local_objects in NoneHere. destruct (local_objects (fn x)) eqn:No; [|discriminate].
        exact (SelectCallRoots.empty_done saved No (Local eq_refl) Older).
      + apply andb_true_iff in Done as [_ Done]. split; [exact Local|].
        unfold done_call in Done. rewrite Orig in Done.
        change (match SelectLocalPrefix.declarations rest with [] => true | _ => false end = true) in Done.
        change (SelectLocalPrefix.declarations rest = []). now destruct (SelectLocalPrefix.declarations rest).
  }
  refine (BufferedInvoke.invoke_segment_with w md os a ge Honest LocalExit route base c s u (start os x) (fn x) st locals (b_label b) lead rest
    (b_jump b) cs m fuel (lowered x) rc d name sig args xs zs g first bs init (start os body) after
    _ Inv State Neg Skip Member Older Plan Ctx Linked Depth NoRoot SavedLocal Home Given Support Mode Room Found Origin Ret Params Blocks Fixed
    Reserve Load Target Boundary Suffix Window (fun mem t => ex_intro _ x (Site mem t)) Len Here Inside _ _ _).
  - intros line InLine. apply Stay. rewrite Code. apply in_or_app. now left.
  - intro Has. assert (Nested : SelectRuntime.nested md).
    { exists (fn x),b,g,(binding_of rc d),args. split; [exact Member|]. split; [exact (nth_error_In _ _ B)|].
      split; [exact (Steps.find_direct_in _ _ _ Find)|]. split; [exact Has|]. left. now exists name. }
    exact (conj (fixed_nested md g pl ctx Lower Alloc Empty Has Nested) Nested).
  - intro v. exists pl,ctx,image. exact (conj Lower (conj Alloc (conj Direct (conj Check eq_refl)))).
  - exists body. split; [exact Y|]. split; [reflexivity|]. unfold body. cbn [action fn lowered context index].
    destruct (has_private_entry _) eqn:Priv; split; [auto| |auto|]; split; [reflexivity| |reflexivity|]; split; [exact Listed|congruence|exact Listed|congruence].
Qed.
(** An ordinary call supplies the stack bound from its entry contract.
    Its replay starts with the same arguments the adapter received. *)
Theorem call_preserving {result : FileCall.exit_contract} (LocalExit : SelectCall.local_exit result)
    (route : routing a) : SelectRuntime.honest w rt -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true -> SelectScope.all_on (family_with true true) md (fun _ => true) = true ->
  forall x c l pc u base, BufferedOrigin.buffered c = true -> fam_call_for true md x = true -> site os md x l pc ->
  item_start os md pc -> BufferedInvoke.indexed (how:=how) w md os a ge base OutsideStep route c l pc u ->
  stays_on route (emitted x) ->
  run_by route (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo (cuts os md)
    (rep os md (BufferedInvoke.indexed (how:=how) w md os a ge base OutsideStep route)) c false l pc u.
Proof.
  intros Honest Built Unique Checks x c l pc u base Test Ok Site AtStart Inv Stay.
  pose proof (proj1 Inv) as [Facts _ _ Program Path _ _ Anchor _ Phase _ _ _].
  destruct Phase as [[_ Phase]|[Suffix _]].
  2: { destruct AtStart as (y & Y & Eq). rewrite Eq in Suffix. now elim (fresh_cut md os Built y Y). }
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ Test Facts Anchor) as Setup.
  pose proof (BufferedBase.public _ _ _ _ Setup) as Ready.
  refine (call_body LocalExit route Honest Built Unique _ x c l pc u base _ Ok Site AtStart
    (BufferedInvoke.ordinary (how:=how) w md os a ge _ _ _ _ _ _ Test Inv) Phase
    (BufferedEntryFunction.same _ _ _ _ how _ _ _ Ready Anchor) _ _ Stay).
  - intros i f pl rc act Y. exact (checked_entry md true true _ _ _ _ _ (SelectScope.checked_on _ _ _ _ Checks Y eq_refl)).
  - right. destruct (BufferedBase.cases _ _ _ Ready) as [G|(h & _ & site & ys & (_ & _ & _ & _ & _ & Link & _) & _)].
    + destruct (PacketRoot.Generic.initial_call _ _ _ G) as (_ & _ & _ & _ & _ & _ & _ & Space & _). exact Space.
    + exact (SelectContext.depths _ _ _ _ Link).
  - intros next Loc. pose proof Program as (V & P & R & Env).
    exact (BufferedLet.typed _ _ _ _ _ how Program Facts
      (proj1 (carry_path_member _ _ _ _ _ _ V P R Env (BufferedBase.member _ _ _ Ready) Path Loc))).
Qed.
End Calls.
