(** A pointer to a global can become a root during the instruction
    that copies it. We follow the caller through the [[getter]] and
    save the pointer before the next instruction can use it. *)

From Stdlib Require Import List String ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64File Amd64Checks Amd64AllocatedHome Located LocatedAllocation LocatedTyped
  SelectRep SelectFile Gimso EmitInst SelectRetained SelectScalar SelectFragment Emit
  Amd64Compiled Amd64StaticUsesLines Amd64Labels Amd64EmitListing SelectLayout SelectDriver
  Amd64AuditCompiler Amd64AuditEffect Amd64Survives SelectMoves SelectLoadForm SelectRoutes
  SelectWindows SelectLoad SelectLet SelectCompare SelectInv LocatedNeed SelectTyped SelectTerms
  SelectGetterForm SelectGetterSetup SelectGetterRoots SelectGetterResult SelectLiveness SelectRuntimePoll SelectPointerFrame SelectRouting.
From Backend Require SelectGetter SelectCold SelectRun.
From Backend Require LocatedCuts SelectRuntime SelectAllocForm SelectMapLocal SelectWeak SelectFunctionGet.
From Backend Require SelectLocalHeapWrite SelectLocalKeep SelectLocalState.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require Import SelectGetterRun.
From Backend Require RootPointerHomes RootGetCall RootGetSetup RootGetCore RootCarry RootReadFacts RootSaved RootPaths RootKind RootUpdate RootPush PacketRoot ProviderLoan ProviderRoot ColdOrigin AdapterCases.
Section File.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv).
Let lo := layout_of md.
Theorem row (mode : routing a) c : PacketRoot.adapter c = true ->
  SelectRuntime.honest w rt -> environment_of md rt ge -> force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  (forall x, In x (items md) -> exists loc, symbol_address rt (origin_label (cx_name (rc_cx (context x))) "c") = Some loc /\
    0 <= loc < size_modulus S64) ->
  AdapterCases.handles OutsideStep w md os a ge mode c [] (fun x _ => fam_get md x = true /\
    forall n (remote:bool), external_name x = (if remote then Some n else None) -> copies_global md n ->
    (remote = false -> SelectWeak.object_value w md ge n) -> forall rep l, OpenLocated.open_reached OutsideStep md ge c l ->
    RootGetCore.at_state OutsideStep (ProviderDelivery.result OutsideStep w ge) w md os a ge mode c n remote rep l).
Proof.
  intros Adapter Honest Environment Built Labels Origins x l pc u inner Site Cut Machine [Ok Core] Inv OpenPath Account.
  pose proof Inv as [Facts Outside Origin (Valid & Plain & Reads & Env) Path Replay Map Anchor _ Phase Roots Locals _].
  pose proof (RootCarry.setup _ _ _ _ _ _ Adapter _ Facts Anchor) as Setup.
  pose proof (RootSaved.ready _ _ _ _ Setup) as Ready.
  pose proof (RootReadFacts.inputs _ _ _ Ready) as Inputs.
  unfold ImageOrigin.backed,ImageOrigin.lent in Map. rewrite Adapter in Map.
  destruct (getter_shape _ _ Ok) as (ord & eb & off & idx & n & d & remote & Act & Test & Dest & Source).
  apply andb_true_iff in Dest as [Dest Check]. unfold SelectAllocForm.result_ok in Dest. cbn zeta in Dest.
  destruct (slot _ _) as [dest|] eqn:Slot; [|discriminate]. rewrite !andb_true_iff,negb_true_iff in Dest.
  destruct Dest as [[[Wide Member] Kept] AddrOk]. apply temp_member in Member.
  destruct (getter_window os md x _ _ _ _ _ _ _ remote Valid Built Labels Act Test AddrOk Wide Slot Check) as (Lines & Len & Empty).
  destruct Site as (X & Fn & Listing & Match). unfold matches in Match. rewrite Act in Match.
  assert (Here : pc = start os x /\ instruction_at x ord eb off (EPlain idx (PAbi [AOrigin; AGetter (get_kind remote n) d])) (lf_at (lc_frame l))).
  { destruct (lf_at _) as [|name [pred|]|]; try contradiction. destruct Match as [Here|[R _]]; [exact Here|].
    rewrite Empty in R. contradiction. }
  clear Match. destruct Here as [Start Site].
  destruct Phase as [[_ Phase]|[Suffix _]].
  2: { subst pc. now elim (SelectFamilies.fresh_cut md os Built x X). }
  destruct Phase as [child fr st cs fuel pc u Frame Load Seed Incoming Before|l pc u Control [entry Active] _|l pc u r' z Resume _ _|].
  4: { destruct Site as (b & pre & g & post & _ & _ & _ & _ & _ & Point & _). discriminate. }
  - destruct Site as (b & pre & g & post & _ & _ & _ & _ & _ & Point & _).
    unfold call_frame in Frame. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks (call_function child)); [discriminate|].
    injection Frame as <-. cbn [lc_frame placed lf_at fr_at] in Point. destruct (variadic_func _); discriminate.
  - subst pc. destruct l as [[f st locals doom pt] cs m fuel]. destruct Control as (Doom & Objects & Neg & _).
    cbn [lc_frame lc_callers lf_fn lf_at lf_locals lf_doomed] in Fn,Doom,Objects,Site. subst f doom.
    pose proof (instruction_position os _ _ _ _ _ _ Act Site) as Pos.
    pose proof (position_lines _ _ _ _ _ Listing _ _ _ Pos) as Placed.
    destruct Site as (b & pre & g & post & B & E & Aligned & Prefix & Pick & Point & _).
    destruct (copy_source _ _ _ _ _ _ _ _ _ _ _ Aligned Prefix Pick (Source _ B)) as (lead & trail & Code & Lead & Trail).
    assert (Next : aligned (lowered x) b eb ((pre ++ [g]) ++ post)) by (now rewrite <- app_assoc).
    destruct (suffix_site os md x X Listing ord b eb (pre ++ [g]) post B E Next)
      as ([Cut' Begin] & extra & rest & Tail & Extra & Site').
    rewrite <- app_assoc in Tail. cbn [app] in Tail. rewrite Code,Tail,<- app_assoc in Point.
    set (ins := lead ++ Let d P Copy [Global n] :: (trail ++ extra) ++ rest).
    assert (Pt : pt = Exec (b_label b) ins (b_jump b)) by (rewrite Point; unfold ins; now rewrite <- app_assoc).
    clear Point. subst pt.
    assert (End : S (S (S (S (S (S (start os x)))))) =
      (S (List.length (before_block os (index x) (fn x) (lowered x) (context x) ord)) +
       List.length (flat_map (reinst_lines (context x) (eb_label eb)) (flat_map chosen (pre ++ [g]))))%nat).
    { unfold start. unfold emitted in Len. rewrite Act in Len |- *. rewrite flat_map_app,Prefix,flat_map_app,length_app.
      cbn [flat_map]. rewrite Pick,app_nil_r. cbn [flat_map]. rewrite app_nil_r. lia. }
    assert (Interior : forall j, (start os x < j < start os x + 6)%nat -> cuts os md j = false).
    { intros j Range. apply (window_interior os md x (start os x) j Built X (Nat.le_refl _)).
      unfold window. rewrite Empty,Nat.sub_diag. cbn [skipn find]. now rewrite Len. }
    destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At.
    pose proof (valid_function_temps _ _ Valid At) as Unique.
    set (pm := lo_place lo (fn x)).
    assert (Pm : pm = allocated_placement (fn x) (lowered x) (context x)).
    { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
    assert (Inventory : pm_temps pm = function_temps (fn x)) by now rewrite Pm.
    assert (LD : pm_lower pm d = HSlot dest).
    { rewrite Pm. cbn [allocated_placement pm_lower]. unfold lower_home. unfold kept in Kept. now rewrite Kept,Slot. }
    rewrite <- Pm in Check. rewrite <- Inventory in Member.
    assert (Kind : forall k, In (d,k) (pm_temps pm) -> k = P).
    { rewrite Inventory in Member |- *. intros k I. exact (LocatedCuts.unique_class _ _ _ _ Unique I Member). }
    assert (Last : prepared_insts (trail ++ extra) = []) by (unfold prepared_insts in *; now rewrite flat_map_app,Trail,Extra).
    destruct Roots as (K & ro & arrays & Heap & Exclude & [Live _] & Wait & Scanned & Free). destruct (Origins x X) as (loc & Symbol & Size).
    rewrite Lines in Placed.
    set (curr := cursor (fn x) st locals cs (b_label b) ins (b_jump b) m fuel).
    set (rel := AdapterCases.either OutsideStep w md os a ge mode c).
    destruct (RootPaths.frame _ _ _ _ _ _ _ _ Adapter Anchor (bounds_at _ _ _ _ _ _ _ _ Active)) as (_ & _ & KeepAnchor).
    refine (RootGetSetup.getter_setup_by a ge mode rel c inner (start os x) u w md K ro arrays entry curr (lowered x) (context x) loc
      (get_operand remote n) d Setup Plan Ctx Check Active Map Live Wait Heap
      Symbol Size Machine Placed (Interior (S (start os x)) ltac:(lia)) (Interior (S (S (start os x))) ltac:(lia)) _).
    intros Prepared Back Current Parents Before TLS Addr Reach Here.
    destruct (placed_cons _ _ _ _ Here) as [Call TailLines].
    assert (Room : (S (S (S (start os x))) < List.length (output_lines os))%nat).
    { apply nth_error_Some. rewrite (proj1 (placed_cons _ _ _ _ TailLines)). discriminate. }
    assert (Copy : In (Let d P Copy [Global n]) (b_insts b)).
    { rewrite (proj1 (proj2 (proj2 Aligned))). apply in_or_app. left. apply in_flat_map.
      exists g. split; [apply in_or_app; right; now left|rewrite Code; apply in_or_app; right; now left]. }
    assert (Copied : copies_global md n).
    { exists (fn x),b,d. split; [exact At|]. split; [exact (nth_error_In _ _ B)|exact Copy]. }
    assert (LocalValue : remote = false -> SelectWeak.object_value w md ge n).
    { intros IsLocal. rewrite IsLocal in Test. destruct Test as [Data|Function]; [now left|].
      right. split; [now apply SelectFunctionGet.local_definition|].
      pose proof (SelectFunctionGet.local_copy _ _ _ _ _ Function At (nth_error_In _ _ B) Copy) as Local.
      destruct (PacketRoot.Generic.initial_functions _ _ _ Ready n Local) as [v Row].
      destruct (SelectRuntime.linked_functions _ _ Honest n v Row) as [Sym _].
      pose proof (linked_function_value _ _ _ Environment _ _ Local Sym) as Lookup. rewrite Z.sub_add in Lookup. now exists v. }
    refine (RootGetCall.getter_roots_by a c inner ge mode rel (S (S (start os x))) _ w md K ro arrays n remote entry (fn x) st locals cs (b_label b) ins (b_jump b) m fuel (lowered x) (context x)
      Valid Plain Reads Built Labels Environment Honest Setup Outside (KeepAnchor (set_reg S64 RSI loc (set_reg S64 RDI (tls (call_machine c)) u)) ltac:(unfold local_bytes; intros; reflexivity))
      (Core n remote ltac:(unfold external_name; rewrite Act; destruct remote; reflexivity) Copied LocalValue rel _ OpenPath) At Plan Ctx Check Prepared Back Before Current Parents
      ltac:(eapply SelectMapLocal.same_words; [| |exact Scanned]; reflexivity) Free TLS Addr Reach Call Room _).
    clear Copy. intros t base cap more ro' arr after Lookup Held AX DX Mapped Frame Retained Live' Wait' Slots Lock Root OldStack Trace KeepWords. rewrite Interior by lia.
    destruct (here _ _ _ _ _ _ _ _ Frame) as (pl & rc & Plan' & Ctx' & Body).
    cbn [after SelectCopy.at_inst lc_frame lf_fn lf_store] in Plan',Ctx',Body. rewrite Plan in Plan'. injection Plan' as <-.
    rewrite Ctx in Ctx'. injection Ctx' as <-.
    assert (Good : slot_ok (context x) entry t dest).
    { eapply (slots _ _ _ _ _ _ _ _ Frame _ _ d P dest Plan Ctx); cbn [after SelectCopy.at_inst lc_frame lf_fn];
      rewrite <- Pm; [exact Member|now right]. }
    assert (Home : output_home pm (context x) entry t d /\ pm_home pm d <> HSlot dest).
    { apply (SelectAllocForm.address_home _ x _ _ _ _ _ Ctx Pm Kept AddrOk). intros e Place.
      eapply (slots _ _ _ _ _ _ _ _ Frame _ _ d P e Plan Ctx); cbn [after SelectCopy.at_inst lc_frame lf_fn];
        rewrite <- Pm; [exact Member|now left]. }
    destruct Home as [Out Sep].
    destruct (RootPaths.frame _ _ _ _ _ _ _ _ Adapter Held (bounds_at _ _ _ _ _ _ _ _ Frame)) as (Parent & Bounds & Saved).
    pose proof (ProviderRoot.below _ _ Parent) as Below.
    destruct Parent as (_ & (_ & _ & _ & _ & Thread & Limit & Top & _) & _).
    pose proof (ColdOrigin.source_preservation w md c (proj2 (ColdOrigin.source_entry _ _ _) (or_intror Ready))) as Preserve.
    destruct (RootSaved.limits _ _ _ _ Setup) as (_ & Apart & _).
    destruct (suspended_at _ _ _ _ _ _ _ _ Frame) as (ls & Chain & Previous).
    destruct (SelectStack.chain_bounds _ _ _ _ _ _ Chain) as (High & Lim & ThreadEq).
    refine (ProviderLoan.transfer a mode OutsideStep (ProviderDelivery.result OutsideStep w ge) ge lo c (cuts os md) rel (cuts os md) (fun _ H => H) false _ _ _ _).
    refine (helper_moves_by md a (ProviderLoan.restricted a mode) ge (cuts os md) _ (PacketTransfer.physical c) entry (fn x) (lowered x) (context x) st locals cs (b_label b) curr (trail ++ extra) rest (b_jump b)
      m fuel t d Copy [Global n] dest (S (S (S (start os x)))) base base _ Plan Ctx Out Wide Slot Member Kind Sep LD
      Bounds Good Body (local_locations _ _ _ _ _ _ _ _ lead _ _ _ _ Lead) Last ltac:(discriminate) _ AX DX TailLines _ _ _); [|apply Interior; lia|apply Interior; lia|].
    { intros fr _. cbn [inst_step op_arg_classes map2_option value_x]. now rewrite Lookup. }
    intros out v next Local State M Private Update Words.
    destruct (reached_live_member _ _ _ _ Valid Plain Reads Env (proj1 Inputs) Path) as (state & Rel & _ & History).
    destruct (carry_path_member _ _ _ _ _ _ Valid Plain Reads Env (proj1 Inputs) Path Local) as (Reach' & _ & Earlier).
    assert (Prior : forall y e, In (y,P) (function_temps (fn x)) -> needed (fn x) (Exec (b_label b) rest (b_jump b)) y ->
      pm_lower pm y = HSlot e -> e <> dest -> needed (fn x) (Exec (b_label b) ins (b_jump b)) y /\ exists p, read_temp pm st y P = Some (WPtr p)).
    { intros y e Class Need SlotY Ne. assert (Other : ~ In y [d]) by (intros [->|[]]; congruence).
      pose proof (proj1 (Earlier y Need Class Other e SlotY)) as LiveY.
      split; [exact LiveY|exact (needed_pointer_inputs _ _ _ _ _ _ Valid Plain Env Inputs Rel History Class LiveY)]. }
    destruct (pair_frame_by w md os a c inner entry (fn x) st (after_poll st t) out locals cs (b_label b) ins rest (b_jump b) m fuel
      t v more more ro' arr dest base _ _ _ Valid At (SelectRuntime.linked_origins _ _ Honest) Slots Preserve (Z.lt_le_incl _ _ Below) Thread Top Bounds ltac:(lia) Frame Plan Ctx Live' Wait' Lock State M Private (fun _ H => H) (fun _ _ H => H) (fun _ _ _ _ H => H)
      Retained Root Update (or_intror (conj (RootPointerHomes.prior_headers _ _ _ _ _ _ _ _ _ _ _ _ _ Active Locals
        ltac:(discriminate) Plan Ctx ltac:(intros e Safe _ _; apply KeepWords; destruct Safe; constructor; assumption)) Words)) Prior) as [Frame' Resident].
    rewrite End,Cut'. apply as_tree,SelectRun.leaf. unfold ProviderLoan.next. rewrite Cut'. apply as_tree,SelectRun.leaf.
    specialize (Saved v Private). unfold RootKind.anchor in Saved. rewrite Adapter in Saved.
    destruct Saved as (? & ? & ? & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Keep).
    eapply RootUpdate.advance; [exact Adapter|exact Inv|exact OpenPath|exact Account|exact Local|reflexivity| |exact Keep|exact Frame'| | | |exact Begin|now apply Site'].
    + unfold PacketRoot.backed. now rewrite M.
    + destruct Resident as (Heap' & Active' & Parents'). exists more,ro',arr. split; [exact Heap'|].
      split.
      { split.
        - refine (SelectLocalHeapWrite.exclude_stack _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Locals Plan Ctx (proj1 Exclude) _).
          intros h obj Found _ KindOf New. exact (OldStack h obj New Found KindOf).
        - eapply RootPointerHomes.result_homes with (K:=more) (ro:=ro');
            [exact Active|exact (here _ _ _ _ _ _ _ _ Frame')|exact Plan|exact Ctx| |reflexivity|reflexivity|reflexivity|
             |exact Words|].
          + eapply SelectAuxCut.registers; [| | |apply Trace; [exact Locals|split; [exact (proj1 Exclude)|]]]; try reflexivity.
            eapply SelectAuxCut.registers; [| | |exact (proj2 Exclude)]; reflexivity.
          + intros e Safe _ _. apply KeepWords. destruct Safe. constructor; assumption.
          + intros lw k Old. eapply home_change; [exact Old|reflexivity|auto|auto|auto|].
            intros q Q. destruct (metadata_at _ _ _ _ _ _ _ _ Heap q Q), (metadata_at _ _ _ _ _ _ _ _ Heap' q Q). split; congruence. }
      split; [|exact Parents'].
      apply at_cut; [|exact Active']. destruct (RootPush.reached_ready _ _ _ _ Valid Plain Reads Env (proj1 Inputs) Path) as [_ [D R]].
      exact (SelectForwardKeep.past_helper (fn x) D (b_label b) lead (Let d P Copy [Global n]) (trail ++ extra) rest (b_jump b) R ltac:(discriminate) Last).
    + eapply SelectLocalState.carry; [exact Locals|reflexivity|reflexivity|reflexivity|discriminate|discriminate| |auto|exact (SelectLocalState.active_base _ _ _ _ (here _ _ _ _ _ _ _ _ Active))|exact (SelectLocalState.active_base _ _ _ _ (here _ _ _ _ _ _ _ _ Frame'))|].
      * symmetry. unfold ins. cbn [SelectLocalState.remaining next cursor lc_frame lf_at].
        rewrite (skip_declarations _ _ Lead). exact (skip_declarations _ _ Last).
      * intros pl rc f Lower Context y k Layout. unfold f in Lower,Context,Layout. cbn [lc_frame lf_fn] in Lower,Context,Layout.
        rewrite Plan in Lower. injection Lower as <-. rewrite Ctx in Context. injection Context as <-.
        eapply SelectLocalKeep.kept_binding; [exact Layout|exact (area _ _ _ _ _ _ _ _ Active _ _ Plan Ctx)|].
        intros e Safe Away _. rewrite (Words e (slot_align _ _ _ _ Safe) ltac:(cbn [lf_fn] in Away; rewrite <- Pm in Away; exact Away)).
        apply KeepWords. destruct Safe. constructor; assumption.
    + split; [reflexivity|]. split; [exact Objects|]. split; [exact Neg|discriminate].
  - subst pc. destruct Resume as (y & Y & R & Bound). pose proof (resume_bound os md _ _ R).
    destruct (file_apart os md x y Built X Y) as [->|[A|A]]; unfold finish in *; lia.
Qed.
End File.
