(** An allocation can run inside the private body of an adapter or
    inside a function it calls. The public [[root]] map must follow
    the new pointer after the private body saves both words. *)
From Backend Require BufferedGrant BufferedAllocSetup.
From Backend Require BufferedAccess BufferedBase FixedSender ConvertedCut ConvertedDelivery RemoteSnapshot RemoteReplay RemoteGrant RootAllocMoves MissEntry BufferBody ConvertedLive LinkedIR.
From Backend Require BufferedOrigin.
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
From Backend Require RootSaved
  PacketRoot PacketTransfer ProviderLoan ProviderRoot ProviderDelivery BufferEntry
  ColdOrigin ImageOrigin AdapterCases AdapterExit Ledger SelectFamilies SelectStack.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Theorem run E w md os {rt} (a : addresses rt (output_lines os)) ge (mode : routing a) x c ys call before flags0 words rc0 l pc u :
  SelectRuntime.honest w rt -> force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  program_ok md ge -> MissEntry.entry w md c before flags0 call ys words rc0 ->
  returns_outside a c /\ BufferedBase.support w md os a mode c ->
  fam_alloc x = true -> site os md x l pc -> reaches mode c pc u -> ConvertedCut.first E w md os a ge c ys c l pc u ->
  run_by mode (OutsideStep:=E) BufferEntry.owned (ConvertedDelivery.returned E w ge call) ge (layout_of md) (cuts os md)
    (ConvertedCut.initial E w md os a mode ge c ys call) c false l pc u.
Proof.
  intros Honest Built Labels Program Entry Outside Ok Site Machine
    (_ & _ & _ & CS & Name & Control & Actual & Replay & Account & Spare & Backed & Roots & Locals & root & Anchor & Active).
  pose proof Entry as ((Parent & Label & _ & Public & Preserve & _) & _ & _ & _ & _ & NoLoc & _ & _ & Upper & _ & _ &
    (Low & Apart0 & Pages) & _ & Parents0 & _).
  pose proof Anchor as (pl0 & addr0 & resume & Plan0 & Zero & Fresh & Child & Return & Lookup & NoCuts & Loan & Saved & Old & Meta & Links & Bytes).
  pose proof Return as (Test & (Pop & _ & SP0 & Floor & Thread & Lim & Head & _) & _).
  set (entry := call_machine root) in *.
  assert (Below : stack entry < stack (call_machine c)) by lia.
  assert (Bound : within c entry) by (split; [lia|exact Lim]).
  assert (Buffered : BufferedOrigin.buffered c = true) by (unfold BufferedOrigin.buffered; now rewrite Test).
  assert (Ready : BufferedAccess.ready w md c).
  { exact (conj Buffered (conj Preserve (conj (conj Low (conj Apart0 (conj Pages
      (conj (BufferBody.arrays_at_entry _ _ _ Public) Upper)))) (conj (ex_intro _ before Parents0) (or_intror (conj Label Public)))))). }
  assert (Setup : BufferedAccess.setup w md c root).
  { constructor; [exact Ready|exact (conj Below (conj Floor (conj Thread (conj Lim (conj Head Loan)))))|].
    intros p H. apply Saved. unfold BufferedOrigin.lent in H. rewrite Buffered in H. exact (proj2 (PacketTransfer.physical_loan _ _ Test) H). }
  assert (Map : FixedSender.backed c u).
  { intros p H. apply Backed. unfold BufferedOrigin.lent in H. rewrite Buffered in H. exact (proj2 (PacketTransfer.physical_loan _ _ Test) H). }
  destruct (BufferedAccess.limits _ _ _ Ready) as (_ & Apart & _).
  pose proof (proj2 (RemoteSnapshot.pointers _ _ _ _ _ _ _ _ _ _ _ Program Entry Replay)) as Inputs.
  destruct (proj2 (ConvertedLive.typed _ _ _ _ _ _ _ _ _ _ _ Program Entry Replay)) as [D R].
  destruct (alloc_shape _ Ok) as (ord & eb & off & idx & d & al & n & src & Act & Align & Input & Dest & Loc).
  apply andb_true_iff in Dest as [Dest Check]. unfold result_ok in Dest. cbn zeta in Dest.
  destruct (slot _ _) as [dest|] eqn:Slot; [|discriminate]. rewrite !andb_true_iff,negb_true_iff in Dest.
  destruct Dest as [[[Wide Member] Kept] Addr]. apply temp_member in Member.
  destruct (alloc_window os md x _ _ _ _ _ _ _ _ _ Built Act Loc Addr Wide Slot Check) as (Lines & Len & Empty).
  destruct Site as (X & Fn & Listing & Match). unfold matches in Match. rewrite Act in Match.
  assert (Here : pc = start os x /\ instruction_at x ord eb off (EPlain idx (PInst (FPlain (Let d P (Alloc al) [n])))) (lf_at (lc_frame l))).
  { destruct (lf_at _) as [|name [pred|]|]; try contradiction. destruct Match as [Here|[Suffix _]]; [exact Here|].
    rewrite Empty in Suffix. contradiction. }
  clear Match. destruct Here as [Start Site].
  pose proof Program as (Valid & Plain & Reads & Env).
    subst pc. destruct l as [[f st locals doom pt] cs m fuel]. destruct Control as (Doom & Objects & Neg & _).
    cbn [lc_frame lc_callers lf_fn lf_at lf_locals lf_doomed] in Fn,Doom,Objects,Site. subst f doom.
    pose proof (instruction_position os _ _ _ _ _ _ Act Site) as Pos.
    pose proof (position_lines _ _ _ _ _ Listing _ _ _ Pos) as Placed.
    destruct Site as (b & pre & g & post & B & Block & Aligned & Prefix & Pick & Point & _).
    pose proof Aligned as (_ & _ & _ & _ & _ & _ & Groups). apply Forall_app in Groups as [_ Groups].
    apply Forall_cons_iff in Groups as [One _].
    destruct (alloc_source _ _ _ _ _ One Pick) as (lead & trail & Code & Lead & Trail).
    assert (Next : aligned (lowered x) b eb ((pre ++ [g]) ++ post)) by (now rewrite <- app_assoc).
    destruct (suffix_site os md x X Listing ord b eb (pre ++ [g]) post B Block Next)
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
    destruct Roots as (K & ro & arrays & Heap & Exclude & [Live _] & Wait & Scanned & Free). rewrite Lines in Placed.
    set (curr := cursor (fn x) st locals cs (b_label b) ins (b_jump b) m fuel).
    set (rel := ConvertedCut.initial E w md os a mode ge c ys call).
    destruct (suspended_at _ _ _ _ _ _ _ _ Active) as (links0 & Chain & _).
    destruct (SelectStack.chain_bounds _ _ _ _ _ _ Chain) as (High0 & Limit & Thread0).
    set (i := Let d P (Alloc al) [n]).
    pose proof (local_locations ge (layout_of md) [] (fn x) st locals cs (b_label b) lead
      (i :: (trail ++ extra) ++ rest) (b_jump b) m fuel Lead) as PrefixIR.
    assert (Operands : operand_reads pm st i).
    { exact (proj1 (ConvertedLive.typed _ _ _ _ _ _ _ _ _ _ _ Program Entry
        (RemoteReplay.local _ _ _ _ _ _ _ _ Program Parent Replay PrefixIR))). }
    assert (Body0 : body pm (context x) entry st u).
    { destruct (here _ _ _ _ _ _ _ _ Active) as (pl & rc & P0 & C0 & Body0).
      cbn [lc_frame lf_fn] in P0,C0. rewrite Plan in P0. injection P0 as <-. rewrite Ctx in C0. now injection C0 as <-. }
    rewrite Pm in Operands,Body0.
    destruct (flight_value x (PacketTransfer.physical c) entry u st i Bound Body0
      (fun y k e => slots _ _ _ _ _ _ _ _ Active _ _ y k e Plan Ctx) Operands ge m (FValue n) src Input Loc
      ltac:(intros y Eq; cbn [flight_arg_val] in Eq; subst n; now left)) as [Allowed Eval].
    cbn [flight_arg_x] in Eval. rewrite <- Pm in Eval.
    refine (BufferedAllocSetup.alloc_setup_by a ge mode rel c (start os x) u w md K ro arrays root entry curr (lowered x) (context x) n src d al
      Setup Plan Ctx Check Active Map Live Wait Heap Machine Placed Loc Allowed (Interior (S (start os x)) ltac:(lia))
      (Interior (S (S (start os x))) ltac:(lia)) Align (Interior (S (S (S (start os x)))) ltac:(lia)) _).
    intros Prepared Back Current Parents Before TLS Arg AlignedArg Reach Here.
    destruct (placed_cons _ _ _ _ Here) as [Call TailLines].
    assert (Compiled : compiles_to_amd64 md (output_lines os)) by (exists os; repeat split; assumption).
    refine (BufferedGrant.allocate_call_by a c root ge mode rel (call_at al (start os x)) _ w md K ro arrays entry (fn x) st locals cs (b_label b) ins (b_jump b)
      m fuel (lowered x) (context x) (read_input S64 src u) al (al >=? sixteen) Valid Plain Reads Compiled Honest Setup Outside At Plan Ctx Check
      Prepared Back Before Current Parents _ _ TLS Arg AlignedArg _ Reach Call _).
    { eapply SelectMapLocal.same_words with (u:=u); [| |exact Scanned]; unfold arguments; destruct (al >=? sixteen); reflexivity. }
    { unfold arguments. destruct (al >=? sixteen); exact Free. }
    { intro Big. eexists. split; [exact (local_run _ _ _ _ _ PrefixIR)|]. exists st. split; [apply loses_same|].
      unfold Semantics.final. cbn [Semantics.step config_of with_store c_frame frame_of fr_at fr_doomed c_mem lc_frame lc_mem lf_at lf_doomed
        i inst_step op_arg_classes map2_option lf_fn lf_store fr_env]. fold pm. rewrite Eval.
      cbn [op_res op_res_int]. apply Z.ltb_lt in Big. now rewrite Big. }
    intros t more flags arr base mem' after Paid Storage Size Grant Fit Mapped Frame Growth Trace KeepWords Room Retained Live' Wait' Slots Lock Root. rewrite Interior by lia.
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
    refine (ProviderLoan.transfer a mode E (ConvertedDelivery.returned E w ge call) ge (layout_of md) c (cuts os md) rel (cuts os md) (fun _ H => H) false _ _ _ _).
    refine (RootAllocMoves.alloc_moves_by md a (ProviderLoan.restricted a mode) ge (cuts os md) _ c entry (fn x) (lowered x) (context x) st locals cs (b_label b) lead (trail ++ extra) rest (b_jump b)
      m fuel t d al n _ dest (S (call_at al (start os x)))
      (fun next => RemoteReplay.replay E md ge c ys next /\ RemoteReplay.replay LinkedIR.E_boundary md ge c ys next /\
        forall y e, In (y,P) (function_temps (fn x)) -> needed (fn x) (Exec (b_label b) rest (b_jump b)) y ->
          pm_lower pm y = HSlot e -> y <> d -> needed (fn x) (Exec (b_label b) ins (b_jump b)) y)
      _ Plan Ctx Out Wide Slot Member Kind Sep LD Bound Good Body Lead Last Eval Size Grant Fit TailLines _ _ _ _);
      [|apply Interior; lia|apply Interior; lia|apply Interior; lia|].
    { intros out Step. exact (RemoteGrant.grant_path E w md ge c ys before flags0 call words rc0 (fn x) st out locals cs
        (b_label b) lead (trail ++ extra) rest (b_jump b) m fuel d al n _ base Program Entry Actual Replay Lead Last (proj1 Size) Grant Fit Step). }
    intros out v next Run (Reach' & Replay' & Earlier) State M Private Update Words.
    assert (Prior : forall y e, In (y,P) (function_temps (fn x)) -> needed (fn x) (Exec (b_label b) rest (b_jump b)) y ->
      pm_lower pm y = HSlot e -> e <> dest -> needed (fn x) (Exec (b_label b) ins (b_jump b)) y /\ exists p, read_temp pm st y P = Some (WPtr p)).
    { intros y e Class Need SlotY Ne. pose proof (Earlier y e Class Need SlotY ltac:(intro Eq; subst y; congruence)) as LiveY.
      split; [exact LiveY|exact (Inputs y Class LiveY)]. }
    assert (Keep : retained_on w md c (cursor (fn x) st locals cs (b_label b) ins (b_jump b) mem' fuel) t more flags arr)
      by (destruct Retained; constructor; assumption).
    assert (BeforeWords : SelectLocalKeep.local_words (context x) (allocated_placement (fn x) (lowered x) (context x)) entry u t).
    { intros e Safe _ _. rewrite (KeepWords e (slot_range _ _ _ _ Safe)). unfold arguments. destruct (al >=? sixteen); reflexivity. }
    pose proof (SelectAuxPrivate.live_headers _ _ _ _ _ _ _ _ Locals (here _ _ _ _ _ _ _ _ Active) ltac:(discriminate) Plan Ctx) as OldHeads.
    pose proof (SelectAuxPrivate.keep_headers _ _ _ _ _ _ OldHeads (area _ _ _ _ _ _ _ _ Active _ _ Plan Ctx) BeforeWords) as Heads.
    destruct (pair_frame_by w md os a c root entry (fn x) st (after_poll st t) out locals cs (b_label b) ins rest (b_jump b) mem' fuel
      t v more more flags arr dest base _ _ _ Valid At (SelectRuntime.linked_origins _ _ Honest) Slots Preserve (Z.lt_le_incl _ _ Below) Thread Head Bound ltac:(lia) Frame Plan Ctx Live' Wait' Lock State M Private (fun _ H => H) (fun _ _ H => H) (fun _ _ _ _ H => H)
      Keep Root Update (or_intror (conj Heads Words)) Prior) as [Frame' Resident].
    rewrite End,Cut'. apply as_tree,SelectRun.leaf. unfold ProviderLoan.next. rewrite Cut'. apply as_tree,SelectRun.leaf.
    left. split; [reflexivity|]. split; [now apply Site'|]. split; [exact Begin|]. split; [exact CS|]. split; [exact Name|].
    split; [split; [reflexivity|split; [exact Objects|split; [exact Neg|discriminate]]]|].
    split; [exact Reach'|]. split; [exact Replay'|]. split; [exact (Ledger.advance w _ _ _ Account Paid)|].
    split.
    { apply (proj2 Paid c locals); [|exact Spare]. cbn [lc_frame lf_fn] in Name. rewrite (Objects ltac:(now rewrite Name)). intros h []. }
    split.
    { intros p H. rewrite M. apply Mapped. unfold BufferedOrigin.lent. rewrite Buffered. exact (proj1 (PacketTransfer.physical_loan _ _ Test) H). }
    split.
    { destruct Resident as (Heap' & Active' & Parents'). exists more,flags,arr. split; [exact Heap'|]. split.
      - apply empty_locals. cbn [lc_frame lf_fn] in Name. change (local_objects (fn x) = []); now rewrite Name.
      - split; [|exact Parents']. apply at_cut; [|exact Active'].
        exact (SelectForwardKeep.past_helper (fn x) D (b_label b) lead i (trail ++ extra) rest (b_jump b) R ltac:(discriminate) Last). }
    split; [intro Has; elim Has; change (local_objects (fn x) = []); cbn [lc_frame lf_fn] in Name; now rewrite Name|].
    exists root. split; [|exact Frame']. exists pl0,addr0,resume. do 12 (split; [assumption|]).
    intros p Range. rewrite Private by (right;left;lia).
    pose proof (SelectReturn.frame_stack root _ _ _ (bounds_at _ _ _ _ _ _ _ _ Active)
      (SelectRep.body_frame _ _ _ _ _ Body0) (area _ _ _ _ _ _ _ _ Active _ _ Plan Ctx)) as SP.
    rewrite (proj1 (proj2 Storage) p); unfold arguments; destruct (al >=? sixteen);
      [apply Bytes; exact Range|apply Bytes; exact Range| | | | | | ].
    all: first [apply SelectRetained.lent_stack; cbn [PacketTransfer.physical call_machine]; unfold entry in *; lia
      |cbn [PacketTransfer.physical call_machine]; unfold entry in *; lia
      |change (stack u + 0 <= p /\ True /\ True); unfold entry in *; intuition lia].
Qed.
