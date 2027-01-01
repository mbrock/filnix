(** When a named call has no compiled fast entry, it can still reach
    a compiled adapter or a library routine. The caller saves the same
    live objects before the linker chooses either path. *)
From Stdlib Require Import List String Bool ZArith Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance ExternalMachine.
From Backend Require Import SelectTerms SelectCrossEdge FunctionImage.
From Backend Require Abi Amd64AuditInterface Amd64AuditWorld SelectPacket SelectImportPacket
  ImageViews ImageRedirectCall ImageRedirectSetup ImageRoutes ImageBinding.
From Backend Require Import Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64Labels Amd64AuditCompiler
  Amd64Compiled Amd64File Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile SelectLayout
  SelectMoves SelectReturn SelectDriver SelectInv SelectWindows SelectRouting SelectInvoke SelectDirect
  SelectReservation SelectImportLane SelectFamilies SelectImportRun ImageLibrary.
From Backend Require SelectTyped SelectRuntime SelectScope SelectFileExit SelectCall SelectPollPath SelectLibrarySpan
  SelectImport SelectOutsideForm SelectStubGetter SelectMixedCaller SelectRoutes SelectSuspended SelectCrossEdge
  FunctionImage ImagePolicy ImageLibraryLines ImageSelection LinkedIR SelectRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require Import ImageRedirect OpenLocated SelectTrack.
From Backend Require SelectCrossProtect LinkedRows InitialCaps Marked FileCuts.
From Backend Require Lift ReturnCut Dispatch ExitHistory PacketRoot DirectFrame DirectMachine.
From Backend Require DirectCall DirectPolicy ImageLocalBindings SelectLifetime SelectReserved.
From Backend Require DirectGetter.
From Backend Require LibraryOffer LibraryReceipt LibrarySegment LibraryTransmit SelectProjection
  LibraryBuffer LibraryPacket SelectLibrary.
From Backend Require Joint JointInvariant JointFamilies DirectManifest NextChoice BufferedOrigin BufferedEvent CallerCut SendCut PacketChoice SelectMixed SelectLocalState SelectFragment SelectRetained.
From Backend Require NextBranch LiveRows JointSegment FastRow RowsAtCut FastCross ColdReply RuntimePath.
From Backend Require LibraryMixed LibraryGeneric LibraryChoice DirectSelect SelectLibraryRoom SelectLocalPrefix.
From Backend Require DeliveryProof DeliveryGrant DeliveryDesign Redirect LiveReturn.
From Backend Require ColdRequest JointPolicy FixedPolicy.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Fixed.
Context {count:nat}.
Context {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable marks : id -> bool.
Variable root : id.
Variable first : function_call.
Variable loader : option ColdRequest.snapshot.
Variable evidence : @SendCut.evidence count.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let effect := FixedPolicy.effect loader extra L.
Variable Linker : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Hypothesis Gates : SendCut.named_with (loader:=loader) (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first.
Hypothesis ExitLaw : SendCut.ordinary_by raw V providers effect evidence.
Hypothesis Report : JointFamilies.packet_return_with (extra:=extra) (loader:=loader) raw locate units relocate V providers root first effect.
Hypothesis Pop : JointFamilies.Pop (extra:=extra) raw V providers.
Hypothesis Redirected : JointFamilies.Redirect (extra:=extra) raw locate units relocate V providers library marks.
Variable i : id.
Variable D : SelectRuntime.footprint.
Variable c : function_call.
Hypothesis ChildRow : JointFamilies.PacketRow_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first i D c BufferedOrigin.ordinary.
Let A := files i.
Let w := ImageViews.active_world V i D.
Let md := program A.
Let ge := env A.
Let sy := Abi.module_symbols md.
Let lo := layout_of md.

(** The checked item identifies the call. Its position in the running
    function gives us the caller's live objects and return address. *)
Theorem row : JointInvariant.entry_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first i D c BufferedOrigin.ordinary ->
  SelectRuntime.ready w md c -> forall os (a:addresses (rt A) (output_lines os)) (mode:routing a),
  force_pieces (Regs.module_code_allocated md) = Some os -> A = File md (output_lines os) (rt A) a ge (table A) ->
  policy_of mode = policy_of (JointPolicy.mode (private:=extra) raw locate units relocate V providers i D BufferedOrigin.ordinary (FixedPolicy.policy (extra:=extra) loader raw locate units relocate V providers root first i D (JointFamilies.ptr arms) evidence) Linker (Services i)) ->
  forall x l pc u, thunk_with true true false false md x = true -> resumes os md x = [] ->
  (exists n tag d args, PacketChoice.packet_request x = Some (n,tag,d,args) /\
    ((PacketChoice.route raw locate units relocate V providers library i x = true /\
      exists j, owner n = Some j /\ SelectRuntime.fast_object (ImageViews.shared_world V) n = None) \/
     (exists sig, tag = SigNumber sig /\
     (RuntimePath.library_path (extra:=extra) loader files locate units relocate V L i D c n sig d args \/
     (Joint.choose_route raw units V providers locate relocate library marks i x = Joint.redirect /\
      Joint.grant_roots (extra:=extra) raw units V providers locate relocate library marks i D c BufferedOrigin.ordinary x /\
      (FixedPolicy.keep loader = true -> ColdReply.reply (extra:=extra) raw locate units relocate V providers library marks i D c BufferedOrigin.ordinary Joint.redirect x) /\
      Redirect.extra raw locate relocate V providers library i x = true))))) ->
  site os md x l pc -> cuts os md pc = true -> reaches mode c pc u ->
  let state := tracking effect md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_by w md os a ge true mode)) in
  state c l pc u -> run_by mode (OutsideStep:=effect) FileCall.owned (ReturnCut.result_by (Gimso.ir_runs (FixedPolicy.effect loader extra L)) w ge) ge lo
    (cuts os md) (rep os md state) c false l pc u.
Proof.
  intros Entry Fixed os a mode Built Listing Policy x l pc u Passed NoResume
    (n0 & sig0 & d0 & args0 & Req & Paths)
    (X & Fn & List & Match) Cut Machine tracked [[Before Inv] [_ Actual]].
  pose proof Gates as (All & _ & _ & _ & Laws & _ & _ & (Pass & _) & _ & Loads & _). pose proof (All i) as Good. fold A in Good.
  pose proof (Loads i) as Load.
  pose proof Entry as (_ & _ & _ & Honest & _).
  destruct Good as (Valid & [Ordinary ReadsOk] & (_ & _ & _ & Unique) & Environment).
  assert (Typed : forall d l, SelectRuntime.ready w md d -> reached md ge d l -> located_operands lo l).
  { intros d here Ok (fuel & init & begin & Neg & Start & Reach). destruct Environment as [Env _].
    exact (SelectTyped.open_operands md ge _ _ _ _ _ _ Valid Ordinary ReadsOk (proj1 Env)
      (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ok))) Start
      (SelectTyped.typed_call w md Valid ge d fuel init begin Env Ok Neg Start) here Reach). }
  rename Passed into Ok. unfold Joint.outside,thunk_with in Ok.
  destruct (action x) as [| |ord eb off op| |] eqn:Act; try discriminate.
  destruct (decode_named (unmark op)) as [[[[idx d] [|name tag]] args]|] eqn:Dec; try discriminate.
  destruct (nth_error _ _) as [b|] eqn:Index; [|discriminate].
  rename tag into sig.
  assert (Request : PacketChoice.packet_request x = Some (name,sig,binding_of (context x) d,args)).
  { unfold PacketChoice.packet_request. now rewrite Act,Dec. }
  rewrite Request in Req. injection Req as <- <- <- <-.
  apply named_spec in Dec. destruct (unmark_spec op (context x) (eb_label eb)) as [Lines Count].
  rewrite Dec in Lines,Count.
  apply andb_true_iff in Ok as [Permit Ok]. rewrite !andb_true_iff,Z.eqb_eq in Ok. destruct Ok as [[[[[[[Kind Linked] Depth] Dest] Input] Source] Room] Check].
  set (rc := context x) in *. set (res := binding_of rc d) in *.
  set (target := SelectLibrarySpan.symbol_for name sig) in *.
  set (invoke := SelectCall.direct_lines rc false (Abi.fast_args args) target).
  assert (Code : emitted x = invoke ++ rfast_result rc Plan.Registers (channels_of d)).
  { unfold emitted. rewrite Act. unfold rc in Lines. rewrite Lines. unfold named_op.
    cbn [reinst_lines rpinst_lines flat_map raction_lines app]. now rewrite app_nil_r. }
  unfold matches in Match. rewrite Act in Match.
  pose proof Inv as [Ready Outside Origin Path Replay Back Phase Roots Program Live Bank].
  destruct Phase as [inner fr st cs fuel pc u Fr _ _ _ _|l pc u Control [s State] Start|l pc u caller dest Resume [Frame (pop & Size & Window & Pending)] _|].
  4: { contradiction. }
  { unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks (call_function inner)); [discriminate|].
    injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _). }
  2: { destruct (lf_at (lc_frame l)) as [| |]; try contradiction. destruct Match as [[-> _]|[Bad _]].
       - exact (False_rect _ (SelectFamilies.fresh_cut md os Built _ X Resume)).
       - rewrite NoResume in Bad. contradiction. }
  destruct l as [[f st locals doom pt] cs m fuel]. destruct Control as (Doom & Local & Neg & _).
  cbn [lc_frame lf_fn lf_locals lf_doomed lf_at] in Fn,Match,Doom,Local. subst f doom.
  destruct pt as [|label [pred|]|]; try contradiction. destruct Match as [[-> At]|[Bad _]]; [|now elim (scalar_start os md x pc invoke d Built X Start Code)].
  pose proof (instruction_position os _ _ _ _ _ _ Act At) as Pos.
  destruct At as (block & pre & group & post & Block & E & Align & Prefix & Pick & Point & _).
  rewrite Index in Block. injection Block as <-.
  destruct (call_source _ _ _ _ _ _ _ _ Align Prefix Pick Count) as (lead & insn & trail & Src & Skip & Trail & Tail).
  destruct (source_spec _ _ _ _ Source) as (rest & Orig & Head). rewrite Orig in Tail. injection Tail as Step Rest.
  pose proof Head as Real. rewrite Rest in Head. apply no_prefix in Head; [subst trail|exact Trail]. cbn [app] in Rest. subst insn.
  rewrite Src,<- app_assoc in Point. cbn [app] in Point. rewrite <- Rest in Point. injection Point as -> -> ->.
  pose proof Program as (_ & Plain & Reads & Env).
  destruct (item_facts _ _ X) as (Member & _ & Plan & Ctx & _). apply nth_error_In in Member.
  set (call := Call res (Global name) args) in *.
  pose proof (local_locations ge lo [] (fn x) st locals cs (b_label b) lead (call::rest) (b_jump b) m fuel Skip) as Loc.
  destruct (carry_path _ _ _ _ _ _ _ Valid Plain Reads Env Ready Path Loc) as [AtCall _].
  set (atcall := mkLConfig (mkLFrame (fn x) st locals None (Exec (b_label b) (call::rest) (b_jump b))) cs m fuel).
  assert (State' : active_frame w md os a c s atcall u).
  { eapply keep_frame_local; [exact Ready|exact State|exact (here _ _ _ _ _ _ _ _ State)|reflexivity|reflexivity|reflexivity|intros p Away; reflexivity]. }
  destruct (packet_at_call w md os a ge false false Typed x c s st locals cs b [] call rest m fuel u args true X Ready State' AtCall Input (incl_refl _)
    (fun _ _ H => H))
    as (xs & zs & Given).
  assert (InBlock : In b (fn_blocks (fn x))) by now apply nth_error_In in Index.
  assert (SourceAt : b_insts b = (flat_map source pre ++ lead) ++ call::rest).
  { rewrite (proj1 (proj2 (proj2 Align))),flat_map_app. cbn [flat_map]. rewrite Src,<- !app_assoc. cbn [app]. now rewrite Rest. }
  assert (InCall : In call (b_insts b)) by (rewrite SourceAt; apply in_or_app; right; now left).
  unfold invoke in Code. clear invoke. rewrite SelectMixedCaller.invoke_lines,<- app_assoc in Code.
  set (invoke := SelectMixedCaller.invoke rc (Abi.fast_args args) target) in *.
  destruct (exit_link _ _ _ (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) Linked) as (_ & q & Slot & _).
  pose proof (position_lines _ _ _ _ _ List _ _ _ Pos) as Placed.
  rewrite Rest in Real.
  assert (Older : SelectSuspended.call_suffix (mkLFrame (fn x) st locals None (Exec (b_label b) rest (b_jump b)))).
  { exists b,(flat_map source pre ++ lead),call,rest. split; [exact InBlock|]. split; [exact SourceAt|now split]. }
  assert (Pm : lo_place lo (fn x) = placement_of x).
  { change (function_placement sy (fn x) = placement_of x). unfold function_placement,sy. now rewrite Plan,Ctx. }
  pose proof (import_destination_spec _ _ Dest) as Home. rewrite <- Pm in Home.
  assert (Span : SelectStubGetter.external md (output_lines os) RefStrong name = true /\
    SelectLibrarySpan.check_for os md name sig args rc d = true /\ exists entry,
    label_pc (output_lines os) target = Some entry /\
    (entry_at os md entry || variadic_thunk md (ins0 "call" [sym target])) = false).
  { destruct sig as [z|r k].
    - destruct (Abi.call_signature _ _) as [sigActual|]; [|discriminate]. rewrite Built,!andb_true_iff in Check.
      destruct Check as [[[_ _] Thunk] Generic].
      destruct (SelectOutsideForm.thunk_spec _ _ _ _ _ Thunk) as (Getter & entry & exit & Target & NoEntry & _).
      exact (conj Getter (conj Generic (ex_intro _ entry (conj Target NoEntry)))).
    - rewrite Built in Check.
      destruct (SelectLibrarySpan.long_spec _ _ _ _ _ _ _ _ Check) as (_ & _ & _ & Span & Getter & Entry0).
      exact (conj Getter (conj Span Entry0)). }
  destruct Span as (Getter & Generic & entry & Target & NoEntry).
  destruct (SelectStubGetter.external_spec _ _ _ _ Getter) as (_ & NoGetter & Direct & Alias & Get & Data).
  destruct (scalar_resume os md x rc false target _ d q (Abi.fast_args args) _ (mixed_free rc (Abi.fast_args args) _) Slot Target Code) as [Len Returns].
  fold target in NoEntry. rewrite NoEntry in Returns. fold (SelectMixedCaller.invoke rc (Abi.fast_args args) target) invoke in Len.
  rewrite Code in Placed. destruct (SelectRoutes.placed_split _ _ _ _ Placed) as [Here Moves].
  pose proof (SelectFamilies.straight md os Built _ _ X Code Returns) as Quiet. rewrite length_app in Quiet.
  destruct (call_successor os md x ord eb b pre group post off op X List Act Index E Align Prefix Pick Real) as [Done Next].
  rewrite <- Rest in Next. unfold finish in Done,Next. rewrite Code,length_app,Nat.add_assoc in Done,Next.
  apply negb_true_iff in Kind.
  assert (External : SelectRuntime.outside_name md name).
  { split; [exists (fn x),b,res,args; auto|]. auto 6. }
  set (site := mkCallSite (b_label b) res name args rest (b_jump b)).
  assert (Alive : SelectLocalState.live w md c atcall u).
  { unfold SelectLocalState.live,SelectLocalState.used_to in Live |- *. cbn [atcall lc_frame lf_at SelectLocalState.remaining] in Live.
    rewrite (SelectFragment.skip_declarations _ _ Skip) in Live. exact Live. }
  pose proof (extend_run _ _ _ _ _ _ Actual (OpenLocated.lift_run _ _ _ _ _ (local_run _ _ _ _ _ Loc))) as Reached.
  assert (Waiting : exists K ro, SelectRetained.caller_demands w md c atcall u K ro).
  { destruct Roots as (K & ro & arrays & _ & _ & _ & Wait & _). now exists K,ro. }
  pose proof (LiveRows.caller (extra:=extra) raw locate units relocate V providers library provide marks i D c atcall site xs u Pass
    Program (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))) AtCall (FastRow.project effect (FixedPolicy.erase loader extra L) md ge c atcall Reached) Waiting Alive Bank eq_refl
    (SelectMixed.mixed_values _ _ _ _ _ _ _ _ ge Given)) as CallCut.
  destruct Paths as [(Test & j0 & Own & Obj)|(z & -> & Paths)].
  { unfold PacketChoice.route in Test. fold owner in Test. rewrite Request,Own,Obj in Test.
    assert (Checked : NextChoice.check files owner locate relocate V i site sig = true) by exact Test.
    destruct (NextBranch.positions raw owner locate relocate V i site sig Checked) as (e & send & Label & Send).
    assert (At : label_pc (code A) target = Some entry) by (rewrite Listing; exact Target).
    change (label_pc (code A) target = Some e) in Label. rewrite At in Label. injection Label as <-.
    destruct (NextBranch.static raw owner locate relocate V i site sig entry send All Checked At Send)
      as (j & binding & point & getter & obj & Row & Object & Pin & Owner & Miss & _ & _ & _ &
        (_ & _ & Found & Name & Pc) & _ & _ & _ & Shape & _ & Find & Global & Free & _ & _ & _ & Rel & Symbol).
    rewrite Name in Pc. destruct (Load site sig Checked j obj _ point Owner Pin Found Pc) as [Header _].
    unfold NextChoice.shape,NextChoice.allowed in Shape. rewrite !andb_true_iff in Shape.
    destruct Shape as [[[[[[_ _] Pre] Eligible] _] _] _].
    destruct (NextChoice.prefix_sound _ _ Pre) as [Ret _].
    change (Abi.call_symbol_signature res args = Some sig) in Symbol.
    assert (Capable : SelectLibrarySpan.capable sig res args = true).
    { change (SelectLibrary.generic_capable res args || SelectLibrary.long_capable res args = true) in Eligible.
      destruct sig; cbn [SelectLibrarySpan.capable]; unfold SelectLibrary.generic_capable,SelectLibrary.long_capable in Eligible |- *;
        rewrite Symbol in Eligible |- *; now rewrite ?orb_false_r in Eligible. }
    change (relocate i target = Some (address_of (addr A) entry)) in Rel.
    assert (InRange : (entry < List.length (output_lines os))%nat).
    { destruct (SelectLibrarySpan.checked _ _ _ _ _ _ _ Capable Generic) as
        (dest & start & send0 & exit & adapter & srcs & _ & _ & _ & Label0 & Setup & _).
      fold target in Label0. rewrite Target in Label0. injection Label0 as <-.
      pose proof (proj1 Setup O _ eq_refl) as First. rewrite Nat.add_0_r in First. apply nth_error_Some. congruence. }
    assert (NoOverride : forall k r, ~ overrides files units i target k r).
    { intros k r Over. pose proof (proj1 Over) as Ne.
      destruct (proj1 Linker i target) as [(j' & q' & _ & [_ Apart] & Rel' & Only)|[[No _]|(z & h & key & _ & No & _)]].
      - destruct (Only k r Over) as [<- <-]. rewrite Rel in Rel'. injection Rel' as Same.
        change (address_of (addr A) entry = address_of (addr (files k)) r) in Same.
        assert (Size : (entry < List.length (code A))%nat) by (rewrite Listing; exact InRange).
        destruct (Amd64File.covers _ _ (addr A) entry Size) as (dst & Line & _).
        rewrite Same in Line. unfold A in Line. rewrite (Apart i (not_eq_sym Ne)) in Line. discriminate.
      - now apply (No k r).
      - now apply (No k r). }
    assert (NoBound : forall z, ~ bound_outside files locate units relocate i target z).
    { intros z (h & key & (_ & _ & Target') & _ & Rel' & Diff & _).
      fold A in Target',Diff. rewrite At in Target'. injection Target' as <-. congruence. }
    assert (LocalCall : stays_on mode invoke).
    { apply ImageLibraryLines.caller. intro v. unfold stays. rewrite Policy.
      refine (direct_here files locate i units relocate target entry v Linker NoOverride NoBound _ _); fold A; rewrite Listing; [exact Target|exact InRange]. }
    fold files A in Miss. fold owner files A in Unique. rewrite Listing in Miss,Unique.
    destruct (SendCut.live_with (extra:=extra) (loader:=loader) raw V providers i locate units relocate root first D c _ atcall site xs (SendCut.named_image_with raw V providers _ _ _ _ _ _ _ _ Gates) Entry CallCut (conj Find (conj Global Free)))
      as (_ & _ & Susp).
    refine (JointSegment.segment (extra:=extra) raw units V providers locate relocate i D All Linker root first loader evidence Services library provide marks Gates ExitLaw Report Pop os a c ChildRow Listing mode
      s u (start os x) (fn x) st locals (b_label b) lead rest (b_jump b) cs m fuel (lowered x) rc d name sig args xs zs binding obj _
      Honest Policy Unique Checked (Load site sig) Before
      (extend_run _ _ _ _ _ _ Actual (OpenLocated.lift_run _ _ _ _ _ (local_run _ _ _ _ _ Loc))) LocalCall
      Machine Inv State Neg Skip Member Older Plan Ctx Linked Depth Local CallCut Susp Home _ _ _ Row Find Global Free Ret _
      Object Pin Header Miss Capable Generic Len Here _ _ _ _).
      - eapply transfer_mixed; [exact Given|]. intros lw cap Root K ro H. apply Root.
        exact (proj2 (proj2 (SelectPollPath.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env Ready Path Loc H))).
      - exists b. auto.
      - split; [exists (fn x),b,res,args; auto|]. exact (conj Direct (conj Alias (conj Get (conj Data Free)))).
      - exact Symbol.
      - intros; apply Quiet; lia.
      - rewrite Len. split; [exact Moves|]. intros k J. apply Quiet. unfold SelectImportPacket.import_pop in J.
        unfold SelectCall.continuation in Len. lia.
      - rewrite Len; exact Done.
      - rewrite Len. intros; apply Next; reflexivity.
  }
  rename z into sig. pose proof (PacketChoice.numeric x) as Numeric. rewrite Request in Numeric.
  clear Request. rename Numeric into Request. cbn iota in Request.
  change target with (SelectOutsideForm.target name sig) in *. clear target.
  set (target := SelectOutsideForm.target name sig) in *.
  destruct (Abi.call_signature _ _) as [sigActual|] eqn:Sig; [|discriminate]. rewrite Built,!andb_true_iff,Z.eqb_eq in Check.
  destruct Check as [[[Safe Eq] Thunk] _]. subst sigActual.
  destruct (SelectOutsideForm.thunk_spec _ _ _ _ _ Thunk) as (_ & e & exit & At0 & _ & Out & Setup & Fast & End).
  fold target in At0. rewrite Target in At0. injection At0 as <-.
  destruct Paths as [Choices|(Test & Grant & Promise & Extra)].
  { destruct Choices as (dst & g & Miss & OutOfImage & Symbol & OutsideGetter & NoOverride & NoBound & Branch).
    assert (TargetAt : find_fn ge name = None /\ external_target ge name = true /\ is_free_name name = false).
    { destruct Branch as [(lib & Imports & Rows)|(lib & binding & obj & Imports & Row & Find & Global & Free & _)].
      - destruct (Rows (b_label b) rest (b_jump b)) as (r & _ & _ & _ & _ & _ & Find & Global & Free & _). auto.
      - auto. }
    destruct (SendCut.live_with (extra:=extra) (loader:=loader) raw V providers i locate units relocate root first D c _ atcall site xs (SendCut.named_image_with raw V providers _ _ _ _ _ _ _ _ Gates) Entry CallCut TargetAt)
      as (_ & _ & Susp).
    assert (Effects : LibraryReceipt.rows (extra:=extra) true md ge atcall site xs).
    { apply (RowsAtCut.rows (extra:=extra) raw V providers i D c atcall site xs Susp Member).
      change (local_objects (fn x) <> [] -> SelectLocalPrefix.declarations rest <> [] -> SelectLibraryRoom.nesting md = true).
      intros Has Pending. destruct (local_objects (fn x)); [contradiction|]. unfold done_call in Permit. rewrite Orig in Permit.
      change (match SelectLocalPrefix.declarations rest with [] => true | _ => false end || SelectLibraryRoom.nesting md = true) in Permit.
      destruct (SelectLocalPrefix.declarations rest); [contradiction|]. exact Permit. }
    fold owner files A in Unique.
    assert (InRange : (entry < List.length (output_lines os))%nat).
    { pose proof (proj1 Setup O _ eq_refl) as At. rewrite Nat.add_0_r in At. apply nth_error_Some. congruence. }
    assert (LocalCall : stays_on mode invoke).
    { apply ImageLibraryLines.caller. intro v. unfold stays. rewrite Policy.
      refine (direct_here files locate i units relocate target entry v Linker NoOverride NoBound _ _); fold A; rewrite Listing; [exact Target|exact InRange]. }
    assert (LocalSetup : stays_on mode (SelectOutsideForm.setup name sig args)).
    { apply ImageLibraryLines.setup_here. intro v. unfold stays. rewrite Policy.
      refine (getter_here files locate i units relocate name g v Linker _ Symbol OutsideGetter). fold A; rewrite Listing; exact NoGetter. }
    destruct Branch as [(lib & Imports & Rows)|(lib & binding & obj & Imports & Row & Find & Global & Free & Ret & Object & Pin & Header & AtEntry & Capable)].
    2: { fold A in Imports,AtEntry. rewrite Listing in Imports,AtEntry,Unique.
      refine (LibraryBuffer.library_effect (extra:=extra) L _ _ (FixedPolicy.bridge loader extra L) w md os a ge lib c mode s u (start os x) (fn x) st locals (b_label b) lead rest (b_jump b) cs m fuel
        (lowered x) rc d name sig args xs zs binding obj dst Honest Imports Unique Miss Before
        (extend_run _ _ _ _ _ _ Actual (OpenLocated.lift_run _ _ _ _ _ (local_run _ _ _ _ _ Loc))) LocalCall LocalSetup _
        Machine Inv State Neg Skip Member Older Plan Ctx Linked Depth Local Effects Home _ _ Row External Find Global Free Ret _
        Object Pin Header AtEntry NoGetter Capable Generic Len Here _ _ _ _).
      - intros v Word. unfold stays. rewrite Policy. exact (LibraryPacket.here files locate i relocate v dst Word OutOfImage).
      - eapply transfer_mixed; [exact Given|]. intros lw cap Root K ro H. apply Root.
        exact (proj2 (proj2 (SelectPollPath.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env Ready Path Loc H))).
      - exists b. auto.
      - fold res. unfold SelectLibrary.generic_capable in Capable. unfold Abi.call_symbol_signature in Capable |- *.
        rewrite Sig in Capable |- *. cbn iota in Capable |- *. destruct (sig =? Abi.never_signature); [|reflexivity].
        destruct (Abi.word_codes _ _); discriminate.
      - intros; apply Quiet; lia.
      - rewrite Len. split; [exact Moves|]. intros k J. apply Quiet. unfold SelectImportPacket.import_pop in J.
        unfold SelectCall.continuation in Len. lia.
      - rewrite Len; exact Done.
      - rewrite Len. intros; apply Next; reflexivity. }
    pose proof (Rows (b_label b) rest (b_jump b)) as Named.
    fold A in Imports,Named. rewrite Listing in Imports,Named.
    pose proof Named as (r & _ & _ & _ & _ & _ & _ & _ & _ & Object & _).
    assert (Route : LibrarySegment.route_by L (FixedPolicy.leaf loader extra) w md os a ge lib c atcall site sig dst d).
    { left. exact (conj External (conj Named (conj (Imports (b_label b) rest (b_jump b)) Miss))). }
    assert (LocalFast : forall v, SelectRuntime.word_at v (get_reg S64 RSI v) = dst -> stays mode SelectImport.fast_line v).
    { intros v Word. unfold stays. rewrite Policy. exact (fast_here files locate i relocate v dst Word OutOfImage). }
    refine (LibraryTransmit.transmit_effect (extra:=extra) L (FixedPolicy.effect loader extra L) w md os a ge c mode (ReturnCut.local_by (Gimso.ir_runs (FixedPolicy.effect loader extra L)) w ge)
      s u (start os x) (fn x) st locals (b_label b) lead rest (b_jump b) cs m fuel (lowered x) rc d name target args xs zs entry
      LocalCall Honest Machine Inv State Neg Skip Member Older Plan Ctx Linked Depth Room _ Target Len Here _ _ _).
    { eapply transfer_mixed; [exact Given|]. intros lw cap Root K ro H. apply Root.
      exact (proj2 (proj2 (SelectPollPath.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env Ready Path Loc H))). }
    { intros; apply Quiet; lia. }
    { now rewrite Len. }
    clear State'.
    clear Live All. intros ls child K ro arrays links _ Reach History Address NZ Sep State' Saved SP Base Range Aligned Map Bytes Live Homes Active Packet Heap' New Slots Scan Lock Child Parents Connected Frames All.
    refine (LibrarySegment.thunk_effect (extra:=extra) L _ _ (FixedPolicy.bridge loader extra L) w md os a ge lib c mode atcall
      (mkCallSite (b_label b) res name args rest (b_jump b)) sig dst entry exit
      (SelectCall.continuation false (start os x + List.length (SelectMixedCaller.setup rc (Abi.fast_args args)))%nat) (lowered x) rc d s u ls child xs zs K ro arrays _ _
      Honest Object Route Before (extend_run _ _ _ _ _ _ Actual (OpenLocated.lift_run _ _ _ _ _ (local_run _ _ _ _ _ Loc))) LocalSetup LocalFast Inv Bank
      Reach History _ Live Homes _ eq_refl Sig NoGetter Setup Fast Out End _ _ _
      Address Plan Ctx Linked NZ Home eq_refl State' Saved (eq_trans SP Base) _ Aligned Room _ _ eq_refl Active _ Packet Heap' New Scan Lock Child Parents Connected Frames All).
    - split; [reflexivity|]. split; [exact Local|]. split; [exact Neg|intros; discriminate].
    - exact Effects.
    - rewrite Len. split; [exact Moves|]. intros k J. apply Quiet. cbn [site_args] in J. unfold SelectImportPacket.import_pop in J.
      unfold SelectCall.continuation in Len. lia.
    - rewrite Len; exact Done.
    - rewrite Len. intros; apply Next; reflexivity.
    - change (limit (call_machine c) <= stack child + 8 + SelectImportPacket.import_pop args <= stack (call_machine c)). lia.
    - unfold backed. now rewrite Map.
    - eapply transfer_mixed; [exact Given|]. intros lw cap Root. apply Root.
      exact (proj2 (proj2 (SelectPollPath.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env Ready Path Loc Active))).
    - intros J Small. eapply transfer_mixed; [exact Given|]. intros lw cap Root. apply Root.
      exact (proj2 (proj2 (SelectPollPath.follow _ _ _ _ _ _ J m ro u Valid Plain Reads Env Ready Path Loc Small))).
  }
  unfold Redirect.extra in Extra. rewrite Request in Extra.
  destruct (DeliveryGrant.checked_redirect raw locate units relocate V providers library i name sig res args Linker Extra)
    as (r & Row & _ & _ & _ & Find & Global & Free & Tag & _ & Ret & Params & Object & _ & _ & Impl & _ & Ext & _).
  destruct (Redirected i D c _ x name sig res args Test Grant Request Linker) as (r' & Row' & _ & _ & Miss & _ & OrdinaryReply).
  rewrite Row in Row'. injection Row' as <-.
  set (binding := LibraryGeneric.binding_for ge name r (LibraryMixed.key name r)).
  assert (ActualParams : map fst (fn_params (SelectImport.callee binding)) = LibraryMixed.params r).
  { unfold binding,LibraryGeneric.binding_for. cbn. rewrite map_map. apply map_id. }
  assert (PlainFn : variadic_func (SelectImport.callee binding) = false).
  { unfold binding,LibraryGeneric.binding_for,variadic_func. cbn. rewrite Ret. destruct res; reflexivity. }
  assert (TargetAt : find_fn ge name = None /\ external_target ge name = true /\ is_free_name name = false) by auto.
  destruct (SendCut.live_with (extra:=extra) (loader:=loader) raw V providers i locate units relocate root first D c _ atcall site xs (SendCut.named_image_with raw V providers _ _ _ _ _ _ _ _ Gates) Entry CallCut TargetAt)
    as (_ & _ & Susp).
  refine (DirectCall.setup_with_locals (OutsideStep:=effect) w md os a ge c (rep os md tracked) mode (ReturnCut.local_by (Gimso.ir_runs (FixedPolicy.effect loader extra L)) w ge)
    s u (start os x) (fn x) st locals (b_label b) lead rest (b_jump b) cs m fuel (lowered x) rc d name target args xs zs
    Inv State Skip Member Plan Ctx Linked Depth Room Given Len Here _ _ _).
  { intros; apply Quiet; lia. }
  { now rewrite Len. }
  intros p v Resume Range Space Packet Bound Line Open.
  refine (FastCross.cross_by (extra:=extra) raw i V providers D effect (FixedPolicy.erase loader extra L) md os a ge (table A) c mode tracked atcall
    (mkCallSite (b_label b) res name args rest (b_jump b)) binding xs zs s u (lowered x) rc d target p v _ _
    Listing _ Honest Inv (FastCross.ordinary effect md ge c atcall _ Reached) Before Susp Bank AtCall
    (replay_local w md ge c _ _ [] Program Ready Replay Loc) _ Alive (fun _ _ H => H) (Laws i) State' eq_refl Member Older Plan Ctx Linked Depth Home eq_refl
    _ Ret (eq_trans ActualParams Params) Given _ eq_refl Range (fun _ _ H => H) Space Packet Bound Line _ Open _ _ _).
  - intros F thread D' Zero Cont Wire Floor Budget Context Enter Provenance Reg.
    assert (Reply : DeliveryDesign.entry w (addr A) ge (LibraryChoice.named library i name) md c BufferedOrigin.ordinary site binding xs m (address_of (addr A) (S p)) v F ->
      SelectImport.registered_at w thread (SelectImport.invoke binding xs m v (address_of (addr A) (S p))) F D' ->
      nth_error (code A) p = Some (ins0 "call" [sym target]) -> (S p < List.length (code A))%nat -> get_reg S64 RSI v = 0 ->
      DeliveryDesign.local_answer files locate relocate i p (ins0 "call" [sym target]) v
        (fun t => exists o last, LibraryOffer.delivery F (SelectRuntime.rebind w D') (SelectImport.invoke binding xs m v (address_of (addr A) (S p))) (address_of (addr A) (S p)) t o last /\ FixedPolicy.leaf loader extra ge site xs m o last)).
    { destruct loader.
      - exact (ColdReply.redirect (extra:=extra) raw locate units relocate V providers library marks i D c BufferedOrigin.ordinary x site sig p v binding xs m F thread D' Redirected Linker (Promise eq_refl) Test Grant Request).
      - exact (OrdinaryReply p v site binding xs m F thread D' eq_refl). }
    fold owner files A in Reply,Miss. rewrite Listing in Reply. cbn [addr code env program] in Reply.
    change (external_at (addr A) (LibraryMixed.destination r) = Some (LibraryMixed.key name r)) in Ext.
    change (SelectImport.entry_for (addr A) (LibraryMixed.destination r) (LibraryMixed.key name r)) in Impl.
    rewrite Listing in Ext,Impl.
    assert (Ask : DeliveryDesign.entry w a ge (LibraryChoice.named library i name) md c BufferedOrigin.ordinary site binding xs m (address_of a (S p)) v F).
    { split.
      - exists r. split; [unfold LibraryChoice.named; cbn [site site_name]; now rewrite term_eqb_refl|].
        split; [unfold DeliveryDesign.tag_ok; cbn [site site_args site_result]; rewrite Sig,Tag; apply Z.eqb_refl|].
        split; [reflexivity|]. split; [symmetry; exact ActualParams|]. split; [reflexivity|].
        split; [rewrite Tag; exact Object|]. split; [exact Ext|]. split; [exact Impl|now left].
      - split; [exact Find|]. split; [exact Global|]. split; [exact Free|]. split; [reflexivity|].
        split; [exact PlainFn|]. split; [exact Ret|]. split; [exact (eq_trans ActualParams Params)|].
        split; [exact Cont|]. split; [exact Budget|]. split; [exact Wire|]. split; [exact Context|]. split; [exact Enter|].
        rewrite BufferedOrigin.fast_fixed by exact (BufferedEvent.fixed _ _ _ Ready). exact Provenance. }
    pose proof (Reply Ask Reg Line Bound Zero) as Answer.
    pose proof Answer as (service & Foreign & Route & _). cbn [site site_name] in Foreign,Route. fold target in Foreign,Route.
    rewrite Policy. exists (fun t => exists o last, LibraryOffer.delivery F (SelectRuntime.rebind w D') (SelectImport.invoke binding xs m v (address_of a (S p))) (address_of a (S p)) t o last /\ FixedPolicy.leaf loader extra ge site xs m o last).
    split; [change (ImagePolicy.leaves files locate relocate i (ins0 "call" [sym target]) v = true); unfold ImagePolicy.leaves; now rewrite Foreign,Route|].
    split; [right; exact Answer|]. clear Safe. intros t (o & last & Delivery & Safe). exists o,last.
    pose proof (LibraryMixed.forget L _ _ (FixedPolicy.bridge loader extra L) _ _ _ _ _ _ Safe) as Old. split.
    + exact (DeliveryDesign.receipt (extra:=extra) w ge site xs m F D' binding _ v t o last Delivery Old).
    + destruct (LibraryMixed.through (extra:=extra) w L ge site xs _ m o last Miss Before Old) as (Accepted & Paid & _).
      pose proof (LiveReturn.pop (extra:=extra) raw V providers i D c atcall site xs o last (proj1 (proj2 (proj2 (proj2 Gates)))) Susp Accepted Paid) as Receipt.
      exact (conj (LibraryMixed.accept L _ _ (FixedPolicy.bridge loader extra L) ge site xs m o last Miss (conj Safe (proj2 Accepted))) (proj2 Receipt)).
  - split; [reflexivity|]. split; [exact Local|]. split; [exact Neg|intros; discriminate].
  - repeat split; assumption.
  - intros K ro Active. exact (proj2 (proj2 (SelectPollPath.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env Ready Path Loc Active))).
  - rewrite Target. discriminate.
  - rewrite <- Resume,Len. split; [exact Moves|]. intros k H. apply Quiet. cbn [site_args] in H.
    unfold SelectImportPacket.import_pop in H. unfold SelectCall.continuation in Len. lia.
  - rewrite <- Resume,Len; exact Done.
  - rewrite <- Resume,Len. intros; apply Next; reflexivity.
Qed.
End Fixed.
End PrivateRoots.
