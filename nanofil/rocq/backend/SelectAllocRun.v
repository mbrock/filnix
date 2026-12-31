(** The compiler places a call in the middle of an [[alloc|allocation]].
    The collector can run there, before the new pointer has a home.
    We resume the IR only after the caller saves both pointer words. *)

From Stdlib Require Import List String ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Backend Require Import Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64File Amd64Checks Amd64AllocatedHome Located LocatedAllocation LocatedTyped
  SelectRep SelectFile Gimso EmitInst SelectRetained SelectScalar SelectFragment Emit
  Amd64Compiled Amd64StaticUsesLines Amd64Labels Amd64EmitListing SelectLayout SelectDriver
  Amd64AuditCompiler Amd64AuditEffect Amd64Survives SelectMoves SelectLoadForm SelectRoutes
  SelectWindows SelectLoad SelectLet SelectCompare SelectInv LocatedNeed SelectTyped SelectTerms
  SelectAllocate SelectAllocForm SelectAllocResult SelectLiveness SelectRuntimePoll SelectPointerFrame
  SelectSpill SelectFlightInputs SelectAccessStep SelectRouting.
From Backend Require SelectReserved SelectLocalApart SelectLocalHeapWrite SelectLocalKeep LocatedCuts SelectRuntime SelectMapLocal SelectEndLocals.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section CallerMode.
Context {allow_locals : bool}.

(** A caller may need to know which address the allocator returned.
    The caller proves a property of the memory at that address, and
    the four moves after the call carry it to the next cut. *)
Theorem alloc_run_with {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge (mode : routing a) :
  SelectRuntime.honest w rt -> validated md -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true -> forall x c l pc u,
  fam_alloc x = true -> site os md x l pc -> cuts os md pc = true -> reaches mode c pc u ->
  inv_by w md os a ge allow_locals mode c l pc u ->
  forall post : Memory.mem -> nat -> Prop,
  (forall ord eb off idx d al n src v t, let p := call_at al (start os x) in
    let name := allocator (al >=? sixteen) in let size := read_input S64 src u in
    let base := SelectRuntime.reg64_at t RAX + 16 in
    action x = Instruction ord eb off (EPlain idx (PInst (FPlain (Let d P (Alloc al) [n])))) ->
    locate (context x) n = Some src -> reaches mode c p v ->
    nth_error (output_lines os) p = Some (ins0 "call" [plt name]) ->
    SelectRuntime.represents_memory w v (lc_mem l) -> SelectRuntime.valid_call w name v ->
    call_helper rt name v = Some t -> SelectRuntime.reg64_at v RSI = size -> fresh (lc_mem l) (heap_req al size) base ->
    post (allocated (lc_mem l) (heap_req al size) base) (S (S (S (S (S p)))))) ->
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge (layout_of md) (cuts os md)
    (fun k r j v => post (lc_mem r) j /\ rep os md (inv_by w md os a ge allow_locals mode) k r j v) c false l pc u.
Proof.
  intros Honest Valid Built Labels x c l pc u Ok Site Cut Machine Inv Evidence Done.
  destruct (alloc_shape _ Ok) as (ord & eb & off & idx & d & al & n & src & Act & Align & Input & Dest & Loc).
  apply andb_true_iff in Dest as [Dest Check]. unfold result_ok in Dest. cbn zeta in Dest.
  destruct (slot _ _) as [dest|] eqn:Slot; [|discriminate]. rewrite !andb_true_iff,negb_true_iff in Dest.
  destruct Dest as [[[Wide Member] Kept] Addr]. apply temp_member in Member.
  destruct (alloc_window os md x _ _ _ _ _ _ _ _ _ Built Act Loc Addr Wide Slot Check) as (Lines & Len & Empty).
  destruct Site as (X & Fn & Listing & Match). unfold matches in Match. rewrite Act in Match.
  assert (Here : pc = start os x /\ instruction_at x ord eb off (EPlain idx (PInst (FPlain (Let d P (Alloc al) [n])))) (lf_at (lc_frame l))).
  { destruct (lf_at _) as [|name [pred|]|]; try contradiction. destruct Match as [Here|[R _]]; [exact Here|].
    rewrite Empty in R. contradiction. }
  clear Match. destruct Here as [Start Site].
  pose proof Inv as [Ready Outside Origin Path Replay Map Phase Roots Program Locals Spare].
  destruct Phase as [inner fr st cs fuel pc u Frame Load Seed Incoming Before|l pc u Control [entry Active] _|l pc u r' z Resume _ _|].
  4: { destruct Site as (b & pre & g & post & _ & _ & _ & _ & _ & Point & _). discriminate. }
  - destruct Site as (b & pre & g & post & _ & _ & _ & _ & _ & Point & _).
    unfold call_frame in Frame. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks (call_function inner)); [discriminate|].
    injection Frame as <-. cbn [lc_frame placed lf_at fr_at] in Point. destruct (variadic_func _); discriminate.
  - subst pc. destruct l as [[f st locals doom pt] cs m fuel]. destruct Control as (Doom & Objects & Neg & _).
    cbn [lc_frame lc_callers lf_fn lf_at lf_locals lf_doomed] in Fn,Doom,Objects,Site. subst f doom.
    pose proof (instruction_position os _ _ _ _ _ _ Act Site) as Pos.
    pose proof (position_lines _ _ _ _ _ Listing _ _ _ Pos) as Placed.
    destruct Site as (b & pre & g & post & B & E & Aligned & Prefix & Pick & Point & _).
    pose proof Aligned as (_ & _ & _ & _ & _ & _ & Groups). apply Forall_app in Groups as [_ Groups].
    apply Forall_cons_iff in Groups as [One _].
    destruct (alloc_source _ _ _ _ _ One Pick) as (lead & trail & Code & Lead & Trail).
    assert (Next : aligned (lowered x) b eb ((pre ++ [g]) ++ post)) by (now rewrite <- app_assoc).
    destruct (suffix_site os md x X Listing ord b eb (pre ++ [g]) post B E Next)
      as ([Cut' Begin] & extra & rest & Tail & Extra & Site').
    rewrite <- app_assoc in Tail. cbn [app] in Tail. rewrite Code,Tail,<- app_assoc in Point.
    set (ins := lead ++ Let d P (Alloc al) [n] :: (trail ++ extra) ++ rest).
    assert (Pt : pt = Exec (b_label b) ins (b_jump b)) by (rewrite Point; unfold ins; now rewrite <- app_assoc).
    clear Point. subst pt.
    assert (End : S (S (S (S (S (call_at al (start os x)))))) =
      (S (List.length (before_block os (index x) (fn x) (lowered x) (context x) ord)) +
       List.length (flat_map (reinst_lines (context x) (eb_label eb)) (flat_map chosen (pre ++ [g]))))%nat).
    { unfold start. unfold emitted in Len. rewrite Act in Len |- *. rewrite flat_map_app,Prefix,flat_map_app,length_app.
      cbn [flat_map]. rewrite Pick,app_nil_r. cbn [flat_map]. rewrite app_nil_r. unfold call_at. destruct (al >=? sixteen); lia. }
    assert (Offset : (start os x + 2 <= call_at al (start os x) <= start os x + 3)%nat)
      by (unfold call_at; destruct (al >=? sixteen); lia).
    assert (Interior : forall j, (start os x < j < call_at al (start os x) + 5)%nat -> cuts os md j = false).
    { intros j Range. apply (window_interior os md x (start os x) j Built X (Nat.le_refl _)).
      unfold window. rewrite Empty,Nat.sub_diag. cbn [skipn find]. rewrite Len. unfold call_at in Range. destruct (al >=? sixteen); lia. }
    destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At.
    pose proof (valid_function_temps _ _ Valid At) as Unique.
    set (pm := lo_place (layout_of md) (fn x)).
    assert (Pm : pm = allocated_placement (fn x) (lowered x) (context x)).
    { unfold pm,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
    assert (Inventory : pm_temps pm = function_temps (fn x)) by now rewrite Pm.
    assert (LD : pm_lower pm d = HSlot dest).
    { rewrite Pm. cbn [allocated_placement pm_lower]. unfold lower_home. unfold kept in Kept. now rewrite Kept,Slot. }
    rewrite <- Pm in Check. rewrite <- Inventory in Member.
    assert (Kind : forall k, In (d,k) (pm_temps pm) -> k = P).
    { rewrite Inventory in Member |- *. intros k I. exact (LocatedCuts.unique_class _ _ _ _ Unique I Member). }
    assert (Last : prepared_insts (trail ++ extra) = []) by (unfold prepared_insts in *; now rewrite flat_map_app,Trail,Extra).
    pose proof Program as (_ & Plain & Reads & Env).
    destruct (reached_live _ _ _ _ _ Valid Plain Reads Env Ready Path) as (state & Rel & _ & History).
    destruct Roots as (K & ro & arrays & Heap & Exclude & [Live _] & Wait & Scanned & Free). rewrite Lines in Placed.
    set (curr := cursor (fn x) st locals cs (b_label b) ins (b_jump b) m fuel).
    set (rel := fun k r j v => Evidence (lc_mem r) j /\ rep os md (inv_by w md os a ge allow_locals mode) k r j v).
    set (i := Let d P (Alloc al) [n]).
    pose proof (local_locations ge (layout_of md) [] (fn x) st locals cs (b_label b) lead
      (i :: (trail ++ extra) ++ rest) (b_jump b) m fuel Lead) as PrefixIR.
    assert (Operands : operand_reads pm st i).
    { destruct Path as (ticks & init & first & Neg' & Start' & Run).
      pose proof (SelectTyped.open_operands md ge _ _ _ _ _ _ Valid Plain Reads (proj1 Env)
        (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))) Start'
        (SelectTyped.typed_call w md Valid ge c ticks init first Env Ready Neg' Start') _
        (rt_trans _ _ _ _ _ Run (OpenLocated.lift_run _ _ _ _ _ (local_run _ _ _ _ _ PrefixIR)))) as Typed. exact Typed. }
    assert (Body0 : body pm (context x) entry st u).
    { destruct (here _ _ _ _ _ _ _ _ Active) as (pl & rc & P0 & C0 & Body0).
      cbn [lc_frame lf_fn] in P0,C0. rewrite Plan in P0. injection P0 as <-. rewrite Ctx in C0. now injection C0 as <-. }
    rewrite Pm in Operands,Body0.
    destruct (flight_value x c entry u st i (bounds_at _ _ _ _ _ _ _ _ Active) Body0
      (fun y k e => slots _ _ _ _ _ _ _ _ Active _ _ y k e Plan Ctx) Operands ge m (FValue n) src Input Loc
      ltac:(intros y Eq; cbn [flight_arg_val] in Eq; subst n; now left)) as [Allowed Eval].
    cbn [flight_arg_x] in Eval. rewrite <- Pm in Eval.
    refine (alloc_setup_by a ge mode rel c (start os x) u w md K ro arrays entry curr (lowered x) (context x) n src d al
      Ready Plan Ctx Check Active Map Live Wait Heap Machine Placed Loc Allowed (Interior (S (start os x)) ltac:(lia))
      (Interior (S (S (start os x))) ltac:(lia)) Align (Interior (S (S (S (start os x)))) ltac:(lia)) _).
    intros Prepared Back Current Parents Before TLS Arg AlignedArg Reach Here.
    destruct (placed_cons _ _ _ _ Here) as [Call TailLines].
    assert (Compiled : compiles_to_amd64 md (output_lines os)) by (exists os; auto).
    refine (allocate_call_by a c ge mode rel (call_at al (start os x)) _ w md K ro arrays entry (fn x) st locals cs (b_label b) ins (b_jump b)
      m fuel (lowered x) (context x) (read_input S64 src u) al (al >=? sixteen) Valid Plain Reads Compiled Honest Ready Outside At Plan Ctx Check
      Prepared Back Before Current Parents _ _ TLS Arg AlignedArg _ Reach Call _).
    { eapply SelectMapLocal.same_words with (u:=u); [| |exact Scanned]; unfold arguments; destruct (al >=? sixteen); reflexivity. }
    { unfold arguments. destruct (al >=? sixteen); exact Free. }
    { intro Big. eexists. split; [exact (local_run _ _ _ _ _ PrefixIR)|]. exists st. split; [apply loses_same|].
      unfold Semantics.final. cbn [Semantics.step config_of with_store c_frame frame_of fr_at fr_doomed c_mem lc_frame lc_mem lf_at lf_doomed
        i inst_step op_arg_classes map2_option lf_fn lf_store fr_env]. fold pm. rewrite Eval.
      cbn [op_res op_res_int]. apply Z.ltb_lt in Big. now rewrite Big. }
    intros t more flags arr base mem' after ValidCall Returned Size Grant Fit Mapped Frame Growth Trace KeepWords Room Retained Live' Wait' Slots Lock Root. rewrite Interior by lia.
    destruct (here _ _ _ _ _ _ _ _ Frame) as (pl & rc & Plan' & Ctx' & Body).
    cbn [after SelectCopy.at_inst lc_frame lf_fn lf_store] in Plan',Ctx',Body. rewrite Plan in Plan'. injection Plan' as <-.
    rewrite Ctx in Ctx'. injection Ctx' as <-.
    assert (Good : slot_ok (context x) entry t dest).
    { eapply (slots _ _ _ _ _ _ _ _ Frame _ _ d P dest Plan Ctx); cbn [after SelectCopy.at_inst lc_frame lf_fn];
      rewrite <- Pm; [exact Member|now right]. }
    assert (Home : output_home pm (context x) entry t d /\ pm_home pm d <> HSlot dest).
    { apply (address_home _ x _ _ _ _ _ Ctx Pm Kept Addr). intros e Place.
      eapply (slots _ _ _ _ _ _ _ _ Frame _ _ d P e Plan Ctx); cbn [after SelectCopy.at_inst lc_frame lf_fn];
        rewrite <- Pm; [exact Member|now left]. }
    destruct Home as [Out Sep].
    refine (alloc_moves w md a mode ge (cuts os md) rel c entry (fn x) (lowered x) (context x) st locals cs (b_label b) lead (trail ++ extra) rest (b_jump b)
      m fuel t d al n _ dest (S (call_at al (start os x))) Program Ready Path Replay Plan Ctx Out Wide Slot Member Kind Sep LD
      (bounds_at _ _ _ _ _ _ _ _ Frame) Good Body Lead Last Eval Size Grant Fit TailLines _ _ _ _);
      [apply Interior; lia|apply Interior; lia|apply Interior; lia|].
    intros out v next Reach' Replay' Earlier State M Private Update Words.
    assert (Prior : forall y e, In (y,P) (function_temps (fn x)) -> needed (fn x) (Exec (b_label b) rest (b_jump b)) y ->
      pm_lower pm y = HSlot e -> e <> dest -> needed (fn x) (Exec (b_label b) ins (b_jump b)) y /\ exists p, read_temp pm st y P = Some (WPtr p)).
    { intros y e Class Need SlotY Ne. pose proof (Earlier y e Class Need SlotY ltac:(intro Eq; subst y; congruence)) as LiveY.
      split; [exact LiveY|exact (needed_pointer _ _ _ _ _ _ _ Valid Plain Env Ready Rel History Class LiveY)]. }
    assert (Keep : retained_on w md c (cursor (fn x) st locals cs (b_label b) ins (b_jump b) mem' fuel) t more flags arr)
      by (destruct Retained; constructor; assumption).
    assert (BeforeWords : SelectLocalKeep.local_words (context x) (allocated_placement (fn x) (lowered x) (context x)) entry u t).
    { intros e Safe _ _. rewrite (KeepWords e (slot_range _ _ _ _ Safe)). unfold arguments. destruct (al >=? sixteen); reflexivity. }
    pose proof (SelectAuxCut.prior_headers _ _ _ _ _ _ _ _ _ _ _ _ Active Locals ltac:(discriminate) Plan Ctx BeforeWords) as Heads.
    destruct (pair_frame w md os a c entry (fn x) st (after_poll st t) out locals cs (b_label b) ins rest (b_jump b) mem' fuel
      t v more more flags arr dest base _ _ _ Valid At (SelectRuntime.linked_origins _ _ Honest) Slots Ready Frame Plan Ctx Live' Wait' Lock State M Private (fun _ H => H) (fun _ _ H => H) (fun _ _ _ _ H => H)
      Keep Root Update (or_intror (conj Heads Words)) Prior) as [Frame' Resident].
    rewrite End,Cut'. apply as_tree. apply SelectRun.leaf. split.
    { rewrite <- End. exact (Done _ _ _ _ _ _ _ _ _ t Act Loc Reach Call (history_at _ _ _ _ _ _ _ _ Before) ValidCall Returned Arg Grant). }
    split; [now apply Site'|]. constructor; try assumption.
    + unfold backed. rewrite M. exact Mapped.
    + apply running; [|now exists entry|exact Begin]. split; [reflexivity|]. split; [exact Objects|]. split; [exact Neg|discriminate].
    + destruct Resident as (Heap' & Active' & Parents'). exists more,flags,arr. split; [exact Heap'|]. split.
      { split.
        - refine (SelectLocalHeapWrite.exclude_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Locals Plan Ctx (proj1 Exclude) _).
          intros h obj Found _ New. destruct (Growth h New) as [Old|Eq]; [exact Old|].
          pose proof (unused_id m base). congruence.
        - assert (Saved : exists J, SelectLocalHomes.local_homes w md c curr u J ro /\
            forall lw cap, SelectRuntime.home_lower w J m ro u lw cap -> SelectRuntime.home_lower w more mem' flags u lw cap).
          { destruct (Trace ltac:(unfold arguments; destruct (al >=? sixteen); exact Locals)
              ltac:(split; [exact (proj1 Exclude)|]; eapply SelectAuxCut.registers; [| | |exact (proj2 Exclude)];
                unfold arguments; destruct (al >=? sixteen); reflexivity)) as (J & Local & Move).
            exists J. split.
            - eapply SelectAuxCut.registers; [| | |exact Local]; unfold arguments; destruct (al >=? sixteen); reflexivity.
            - intros lw cap Old. eapply home_change; [apply Move|reflexivity|auto|auto|auto|].
              + eapply home_change; [exact Old|reflexivity|auto|auto|auto|].
                intros z Z. unfold arguments. destruct (al >=? sixteen); now split.
              + intros z Z. unfold arguments. destruct (al >=? sixteen); now split. }
          destruct Saved as (J & Homes & Move).
          eapply SelectAuxCut.result_homes; [exact Active|exact (here _ _ _ _ _ _ _ _ Frame')|exact Plan|exact Ctx|exact Homes|reflexivity|reflexivity|
            |exact BeforeWords|exact Words|].
          { intros y k h MemberY Lookup j Lo Hi.
            destruct (Locals ltac:(intro NoLocal; rewrite NoLocal in MemberY; contradiction)) as (_ & _ & _ & _ & _ & _ & _ & _ & All).
            pose proof (proj2 (All _ _ Plan Ctx y k MemberY)) as Value.
            destruct (existsb _ _) in Value; [destruct Value as [Bad _]; congruence|].
            destruct Value as (id & LookupId & _ & _ & _ & Found & Bytes & _).
            rewrite Lookup in LookupId. injection LookupId as <-.
            exact (proj2 (proj2 (SelectLocalFrame.old_byte _ _ _ _ _ _ Grant Found eq_refl eq_refl (Bytes (8*j) ltac:(lia))))). }
          intros lw cap Old. eapply home_change; [exact (Move _ _ Old)|reflexivity|auto|auto|auto|].
          intros z Z. destruct (metadata_at _ _ _ _ _ _ _ _ Heap z Z), (metadata_at _ _ _ _ _ _ _ _ Heap' z Z). split; congruence. }
      split; [|exact Parents'].
      apply at_cut; [|exact Active']. destruct (reached_ready _ _ _ _ _ Valid Plain Reads Env Ready Path) as [_ [D R]].
      exact (SelectForwardKeep.past_helper (fn x) D (b_label b) lead (Let d P (Alloc al) [n]) (trail ++ extra) rest (b_jump b) R ltac:(discriminate) Last).
    + intros Has. destruct (Locals Has) as (Outer & Caller & Once & UniqueBases & Low & Span & High & Future & All).
      split; [exact Outer|]. split; [exact Caller|]. split; [exact Once|]. split; [exact UniqueBases|].
      split; [exact Low|].
      assert (Decl : SelectLocalPrefix.declarations ins = SelectLocalPrefix.declarations rest).
      { unfold ins. rewrite (skip_declarations _ _ Lead). exact (skip_declarations _ _ Last). }
      cbn [SelectLocalState.used_to SelectLocalState.remaining lc_frame lf_at] in Future,All,Span. rewrite Decl in Future,All,Span.
      cbn [next cursor SelectLocalState.used_to SelectLocalState.remaining lc_frame lc_callers lf_fn lf_at].
      split; [exact Span|]. split; [exact High|].
      split.
      * intros Pending. pose proof (Future Pending) as Space.
        apply Room; [apply (SelectRuntime.local_stable _ _ _ (SelectRuntime.initial_locals _ _ _ Ready)); destruct Caller as [Caller|Nested]; [left; now rewrite <- Caller|now right]|
          eapply Z.le_trans; [exact Low|exact (proj1 Span)]|exact (history_at _ _ _ _ _ _ _ _ Before)|exact Space].
      * intros pl rc Lower Context y k MemberY. cbn [next cursor lc_frame lf_fn] in Lower,Context.
        rewrite Plan in Lower. injection Lower as <-. rewrite Ctx in Context. injection Context as <-.
        destruct (All _ _ Plan Ctx y k MemberY) as [Layout Value]. split; [exact Layout|].
        rewrite (SelectLocalState.active_base _ _ _ _ (here _ _ _ _ _ _ _ _ Active)) in Value.
        rewrite (SelectLocalState.active_base _ _ _ _ (here _ _ _ _ _ _ _ _ Frame')).
        pose proof (SelectLocalKeep.kept_binding (SelectLocalState.local_cursor (fst (SelectRuntime.local_space w)) cs,SelectLocalState.used_to w next) _ _ _ _ u v m _ _ Layout (area _ _ _ _ _ _ _ _ Active _ _ Plan Ctx)
          (fun e Safe Away No => eq_trans (Words e (slot_align _ _ _ _ Safe) ltac:(cbn [lf_fn] in Away; rewrite <- Pm in Away; exact Away))
            (BeforeWords e Safe Away No))) as Both.
        cbn [next cursor lc_frame lf_at SelectLocalState.remaining]. destruct (existsb _ _) in Value |- *.
        { exact (conj (proj1 Value) (proj1 Both (proj2 Value))). }
        destruct Value as (old & LookupOld & Installed). exists old. split; [exact LookupOld|].
        eapply SelectLocalApart.allocated_local with (s:=entry); [exact Grant|].
        exact (proj2 Both old Installed).
    + destruct (proj2 (SelectEndLocals.end_locals w md ge c (fn x) st locals cs (b_label b) ins (b_jump b) m fuel u _ _ K
        Program Ready Path Plan Ctx Objects Locals (proj1 Exclude)) _ (history_at _ _ _ _ _ _ _ _ Before)) as (alt & Pop & Hist & _).
      unfold balance in Spare |- *. destruct allow_locals.
      * intros High Stable low count StartLow Nonnegative Initial.
        destruct (suspended_at _ _ _ _ _ _ _ _ Active) as (ls & Chain & Count).
        destruct Wait as (links0 & Waiting & _).
        pose proof (SelectReserved.waiting_rows _ _ _ _ _ _ _ _ _ _ _ Chain Waiting
          (SelectReserved.older_names _ _ _ _ _ Valid Plain Reads Env Ready Path)) as Rows.
        pose proof (SelectBank.pop_spare w c locals _ m alt Spare Pop High Stable low count StartLow Nonnegative Initial) as After.
        assert (Left : SelectReserved.local_rows w alt (flat_map (fun p => lf_locals (fst p)) cs)).
        { intros oid0 I r Found Life. destruct (proj1 (Machine.invalidate_locals_kept _ _ _ Pop) _ _ Found) as (old & Was & [->|[_ ->]]);
            [exact (Rows oid0 I old Was Life)|discriminate]. }
        destruct (SelectReserved.clear_rows _ _ _ _ _ _ _ Stable Hist Left After) as (empty & Rep & FreeSpace).
        eapply SelectBank.after_grant; [exact (Spare High Stable low count StartLow Nonnegative Initial)|exact (Room Stable _ count empty StartLow Rep FreeSpace)].
      * destruct Spare as [EmptyCallers Spare]. split; [exact EmptyCallers|]. intros High Stable count Nonnegative Initial.
        pose proof (Spare High Stable count Nonnegative Initial) as Slice.
        pose proof (Room Stable _ count alt (Z.le_refl _) Hist (SelectBank.restore _ _ _ _ _ _ Slice Pop)) as Clear.
        eapply SelectBank.after_grant; [exact Slice|exact Clear].
  - subst pc. destruct Resume as (y & Y & R & Bound). pose proof (resume_bound os md _ _ R).
    destruct (file_apart os md x y Built X Y) as [->|[A|A]]; unfold finish in *; lia.
Qed.

(** Callers that do not track the returned address can forget it
    once the machine has saved both words of the pointer. *)
Corollary alloc_run {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge (mode : routing a) :
  SelectRuntime.honest w rt -> validated md -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true -> run_family_by w md os a ge allow_locals mode (result:=result) fam_alloc.
Proof.
  intros Honest Valid Built Labels x c l pc u Ok Site Cut Reach Inv.
  pose proof (alloc_run_with (result:=result) (OutsideStep:=OutsideStep) w md os a ge mode
    Honest Valid Built Labels x c l pc u Ok Site Cut Reach Inv (fun _ _ => True) ltac:(intros; exact I)) as Run.
  eapply settle_by; [|exact Run]. intros last j v _ [_ Rep]. exists last. split; [apply rt_refl|exact Rep].
Qed.
End CallerMode.
