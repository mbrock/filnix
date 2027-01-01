(** The active caller reads a function pointer before it chooses a call sequence. A target in the same file
    needs a local proof. Other targets either cross a file boundary, enter a library adapter or fail the
    pointer check. *)

From Backend Require ColdRequest PointerMode Rows PointerFrames PointerEdge ColdPointerCut PointerChild.
From Stdlib Require Import String List ZArith Lia Relations Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Semantics ExternalMachine.
From Backend Require PointerRuntime.
From Backend Require Import SelectTerms Plan Layout Regs Amd64Word Amd64Memory Amd64File Amd64Labels
  Amd64AuditCompiler Amd64StaticUsesLines Located LocatedAllocation SelectRep SelectStack SelectCall
  SelectDriver SelectRuntime SelectInv SelectFragment OpenLocated SelectImportLane SelectRouting
  SelectCrossEdge FunctionImage ImageViews Text SelectReturn SelectAccessStep SelectTrack SelectLayout
  SelectCopy SelectLiveness SelectFamilies SelectWindows LocatedTyped SelectDirect SelectReservation.
From Backend Require SelectMixed BufferedOrigin Lift DirectManifest NextChoice JointFamilies JointInvariant
  LibraryOffer PointerCut Amd64Compiled SelectDynamicForm CallerTag SelectFastWindow SelectIndirectSetup
  SelectRoutes PointerItem PointerClass CallerBoth LiveRows Sites Indirect SelectFastForm SelectTyped
  SelectPollPath CallerReject CallerOutside SelectFastSetup SelectLocal SelectRejected OutsideRow
  PointerLocal.
From Backend Require SendCut PacketFixed RemoteSite PacketPointer PacketPointerSegment PacketPointerRows
  OutsideDispatch OutsideEvidence OpaqueService ServiceBoundary ServiceOld SelectIndirectRun SelectRun.
Import ListNotations.
Local Open Scope Z_scope.
Section Run.
Context {extra : list Values.ptr}.
Context {loader : option ColdRequest.snapshot}.
Context {count:nat} {arms:JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Context (raw:id -> file) (locate:Z -> option (id * nat)) (units:id -> nat) (relocate:id -> string -> option Z)
  (V : @views count) (providers:list (name * id)) (library:id -> LibraryOffer.manifest) (provide:id -> name -> bool)
  (marks:id -> bool) (root:id) (first:function_call).
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Let E := Rows.effect loader extra L.
Hypothesis Gates : SendCut.named_with (loader:=loader) (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first.
Hypothesis Checks : PacketFixed.checks_with (snapshot:=loader) (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks root first.
Variable evidence : @SendCut.evidence count.
Hypothesis Reports : PointerEdge.reports (extra:=extra) (loader:=loader) raw locate relocate V providers evidence.
Hypothesis OrdinaryExit : SendCut.ordinary_by raw V providers E evidence.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Variable i : id.
Variable D : footprint.
Let w := active_world V i D.
Let ptr := JointFamilies.ptr arms.
Variable shared : Z -> option string.
Hypothesis Replies : PointerFrames.replies (arms:=arms) (loader:=loader) (extra:=extra) raw locate units relocate V providers root first shared.

(** Both inventories check the same row for a function in this file.
    The caller does not need to know how they checked other files. *)
Definition local_rows T os x := exists row outside,
  RemoteSite.check_by raw V providers locate marks T i row outside os x = true /\
  forall d args sig n, DirectManifest.owner providers n = Some i -> row d args sig n = true ->
    Sites.row raw V providers locate marks i d args sig n = true.
Definition current := PacketPointerSegment.current (arms:=arms) raw locate V providers marks i D
  local_rows (fun T _ x => PointerLocal.loaded raw V providers T i x)
  (PacketPointerRows.grant (extra:=extra) (arms:=arms) raw locate V providers shared i).
Hypothesis Supply : current.
Hypothesis Runtime : forall os x, ptr i os x = true -> PointerRuntime.reached_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first.
Let pol := policy_of (PointerMode.mode (loader:=loader) (extra:=extra) raw V providers ptr locate units relocate root first evidence Linked Services i D BufferedOrigin.ordinary).
Let A := files i.
Let ge := env A.
Let md := program A.
Let lo := layout_of md.
Local Open Scope string_scope.
Local Open Scope list_scope.
Theorem active {result:FileCall.exit_contract} (LocalExit:SelectCall.local_exit result) os (a:addresses (rt A) (output_lines os)) (route:routing a)
    c x ord eb off op idx d p sig args size cells need results st locals cs pt m fuel parent u :
  let before := mkLConfig (mkLFrame (fn x) st locals None pt) cs m fuel in
  let pc := start os x in
  A = File md (output_lines os) (rt A) a ge (table A) -> policy_of route = pol ->
  JointInvariant.entry_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first i D c BufferedOrigin.ordinary ->
  (local_objects (fn x) <> [] -> 2^47 <= fst (local_space w) /\ stable w) ->
  Amd64Compiled.force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> listing os (index x) (fn x) (lowered x) (context x) ->
  SelectDriver.action x = Instruction ord eb off op -> instruction_at x ord eb off op pt ->
  SelectDynamicForm.decode op = Some (idx,d,p,sig,args,size,cells,need,results) -> ptr i os x = true ->
  tracking E md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_by w md os a ge true route)) c before pc u ->
  frame_ready before -> active_frame w md os a c parent before u -> SelectRouting.reaches route c pc u ->
  (exists n lw g, pair_input (context x) parent u (Tmp p) lw lw /\
    Term.lookup p (view (lo_place lo (fn x)) st) = Some (WPtr (mkPtr lw (Fn n))) /\
    function_lower w n = Some lw /\ function_pointer ge n = Some (mkPtr lw (Fn n)) /\
    DirectManifest.owner providers n = Some i /\ find_fn ge n = Some (Semantics.Defined g) /\
    find_direct n md = Some (Semantics.Defined g) /\
    SelectDynamicForm.path_facts md sig args (Abi.result_ret (binding_of (context x) d)) n g /\
    fam_dynamic_for true md x = true /\ PointerLocal.entries raw V providers i n lw g sig D /\
    PointerLocal.private raw V providers i n g args) \/
          run_by route (OutsideStep:=E) FileCall.owned result ge lo (cuts os md)
            (rep os md (fun d last h v =>
              tracking E md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_by w md os a ge true route)) d last h v \/
              ptr i os x = true /\ exists dest,
                tracking E md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_at_by w md os a ge true route [dest])) d last h v)) c false before pc u.
Proof.
  intros before pc Listing Policy Called Laws Built Unique X Listed Act At Dec On [[Trace Inv] [_ Actual]] Control State Machine.
  pose proof Gates as (All & _ & _ & _ & _ & _ & _ & [Pass _] & _).
  destruct (Supply os x Built X On) as (T & row & outside & Reg & Low & Check & Clean & Checked & Load & Give).
  destruct (RemoteSite.inventory_by raw V providers locate marks T i row outside os x Reg Check) as (Ok & _ & Coverage & _).
  pose proof Ok as Family. unfold fam_dynamic_for,SelectDynamicForm.admits in Ok. rewrite Act,Dec in Ok.
  destruct (nth_error _ _) as [b|] eqn:B; [|discriminate]. apply andb_true_iff in Ok as [_ Ok].
  destruct (slot _ _) as [aux|] eqn:Slot; [|discriminate]. destruct (Abi.call_signature _ _) eqn:Signature; [|discriminate].
  rewrite !andb_true_iff,Z.eqb_eq in Ok.
  destruct Ok as [[[[[[[[[[[[[[Framed Depth] Dest] Input] Pointer] Aux] Source] _] _] _] Dispatch] _] _] Single] _].
  pose proof Inv as [Ready Outside Origin Path Replay Back _ Roots Program Live Bank].
  pose proof Program as (Valid & Plain & Reads & Env).
  assert (Typed : forall c0 l, ready w md c0 -> reached md ge c0 l -> located_operands lo l).
  { intros c0 l Ready0 (ticks & init & first0 & Neg & Start & Reach).
    exact (SelectTyped.open_operands md ge _ _ _ _ _ _ Valid Plain Reads (proj1 Env)
      (proj1 (proj1 (ready_at _ _ _ Ready0))) Start
      (SelectTyped.typed_call w md Valid ge c0 ticks init first0 Env Ready0 Neg Start) l Reach). }
  pose proof At as (block & pre & group & post & Block & Alloc & Align & Prefix & Pick & Point & _).
  rewrite B in Block. injection Block as <-.
  destruct (SelectFastForm.source_spec _ _ _ _ _ Source) as (q & rest & Tail & Ghost & MemberQ & Real).
  pose proof (SelectDynamicForm.decode_spec _ _ _ _ _ _ _ _ _ _ Dec) as (Form & HasFast & Channel). subst op.
  set (op := SelectDynamicForm.dispatch idx d p sig args size cells need results) in *.
  destruct (SelectFastWindow.fast_source _ _ _ _ _ _ _ _ _ _ _ _ _ Align Prefix Pick eq_refl Real Tail)
    as (lead & Src & Skip & Rest).
  rewrite Src,<- app_assoc in Point. cbn [app] in Point. rewrite <- Rest in Point. subst pt.
  set (rc := context x) in *. set (rawcall := RawCall (binding_of rc d) (Tmp q) args) in *.
  set (check := Let q F CheckFunction [Tmp p]) in *.
  pose proof (local_locations ge lo [] (fn x) st locals cs (b_label b) lead (check::rawcall::rest) (b_jump b) m fuel Skip) as Loc.
  pose proof Roots as (K & ro & arrays & Heap & _ & [Active _] & Wait & _).
  destruct (SelectPollPath.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env Ready Path Loc Active) as (Reach & AtCheck & Current).
  destruct (pair_at w md true false x parent st locals cs (b_label b) (check::rawcall::rest) (b_jump b) m fuel u (Tmp p) X Pointer
    (here _ _ _ _ _ _ _ _ State) (Typed _ _ Ready AtCheck) ltac:(intros tmp [= <-]; now left))
    as (addr & lw & cap & Pair & Read & Wide & Root).
  assert (Small : wrap S64 addr = addr).
  { destruct Pair as [H _]. destruct (nm_find _ _) in H.
    - rewrite H. apply wrap_wrap.
    - destruct H as (e & _ & _ & ->). apply wrap_small,read_at_range. }
  specialize (Read ge). rewrite Small in Read.
  assert (Value : Term.lookup p (view (lo_place lo (fn x)) st) = Some (WPtr (mkPtr addr cap))).
  { unfold value_x in Read. destruct (Term.lookup _ _); exact Read. }
  specialize (Root K ro Current).
  pose proof (Clean ord eb off op idx d p sig args size cells need results
    D c st locals cs _ m fuel parent u addr lw cap K ro Act At Dec Path Pair Value Root) as Clear.
  destruct (PointerClass.classify_by raw V providers T i D K m ro u lw cap addr Reg Low Coverage Root)
    as [Opaque|[[Bad Globals]|(n & Eq & Addr & InNames & Pin & Global & Good & Choices)]].
  { exact (False_rect _ (Clear Opaque)). }
  { right. pose proof Called as (_ & _ & _ & Honest & _).
    destruct (item_facts _ _ X) as (_ & _ & Plan & Ctx & _).
    destruct (here _ _ _ _ _ _ _ _ State) as (pl' & rc' & P & C & Body).
    change (Abi.lower_function (Abi.module_symbols md) (fn x) = Some pl') in P. rewrite Plan in P. injection P as <-.
    change (allocated_context (Abi.module_symbols md) (fn x) (lowered x) = Some rc') in C. rewrite Ctx in C. injection C as <-.
    pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area. pose proof (body_frame _ _ _ _ _ Body) as Frame.
    destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & _).
    destruct (chain_bounds _ _ _ _ _ _ Chain) as (Top & Limit & _).
    destruct (SelectLocal.call_space _ _ _ _ _ _ _ _ Ready Back Chain Frame Area Framed
      (entry_aligned _ _ _ _ _ _ _ _ State) Depth) as (Range & Floor & _).
    pose proof (position_lines _ _ _ _ _ Listed _ _ _ (instruction_position os _ _ _ _ _ _ Act At)) as Placed.
    destruct (SelectFastWindow.emitted_fast _ _ _ _ _ _ _ _ _ _ _ _ _ Act HasFast) as [middle Code].
    unfold SelectFastWindow.invoke in Code. rewrite SelectIndirectSetup.split_send in Code.
    set (pop := reservation (Abi.fast_args args)).
    set (invoke := SelectFastWindow.prefix rc (eb_label eb) idx p sig ++ SelectIndirectSetup.fast_send rc (Abi.fast_args args)).
    set (moves := release pop ++ rfast_result rc Registers (channels_of d)).
    set (done := local_label (rc_cx rc) (eb_label eb) (decimal idx) "done").
    set (tail := ins0 "jmp" [sym done] :: middle ++ [label done]).
    assert (Split : emitted x = invoke ++ moves ++ tail).
    { unfold invoke,moves,pop,tail,done,rc. rewrite Code. now rewrite <- !app_assoc. }
    destruct (SelectFastWindow.resume_points os md x _ _ _ Split Single) as [Return Returns].
    pose proof Placed as FullCode. rewrite Split in FullCode.
    pose proof (SelectFastWindow.jump_label _ _ invoke moves done middle Unique FullCode) as Jump.
    rewrite Rest in Real.
    destruct (call_window os md x ord eb b pre group post off op d invoke tail st locals cs pop Built X Listed Act B Alloc Align Prefix Pick Real
      Split (or_intror (ex_intro _ done (ex_intro _ _ (conj eq_refl Jump)))) Return Returns Placed) as (Here & Inside & _).
    unfold invoke,SelectFastWindow.prefix,SelectFastSetup.guard_lines in Here,Inside.
    rewrite <- !app_assoc,app_assoc in Here. rewrite !length_app in Inside.
    refine (CallerReject.reject_run (OutsideStep:=E) LocalExit w md os x a ge route c parent before
      (at_inst (fn x) st locals cs (b_label b) (check::rawcall::rest) (b_jump b) m fuel) u p addr lw cap K ro arrays _ _ Clear Built Unique X Dispatch Honest Ready
      State Area (proj1 Frame) ltac:(lia) Pair _ Root ltac:(intros _; exists p,addr; split; [reflexivity|exact Value]) Globals Bad Reach
      (SelectRejected.failed_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Value Bad) (proj1 (SelectRoutes.placed_split _ _ _ _ Here)) _).
    - destruct Heap. constructor; assumption.
    - intros h H. rewrite length_app in H. fold rc in H. apply Inside. unfold pc in *. lia. }
  subst cap addr.
  destruct Choices as [[Own (g & Find)]|Choices].
  { left. exists n,lw,g. split; [exact Pair|]. split; [exact Value|]. split; [exact Pin|]. split; [exact Global|].
    split; [exact Own|]. split; [exact Find|].
    destruct Checked as (local & test & Site & Same).
    destruct (RemoteSite.decoded_by raw V providers locate marks T i local test os x ord eb off op idx d p sig args size cells need results _
      Site Act Dec eq_refl) as (_ & _ & _ & _ & Rows).
    apply forallb_forall with (x:=n) in Rows; [|exact InNames].
    assert (Lower : ImageEnvironment.lower T n = Some lw) by (rewrite <- Low; exact Pin).
    destruct (PointerLocal.resolve_by raw locate V providers marks T i x _ args sig n lw g D (All i)
      Load (Same _ _ _ _ Own Rows) Lower Own Find) as (Dir & Facts & Words).
    exact (conj Dir (conj Facts (conj Family (conj Words
      (proj2 Load _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Act Dec Lower Own Find))))). }
  right. assert (Find : find_fn ge n = None) by (destruct Choices as [(_ & _ & _ & _ & F & _)|(_ & _ & F & _)]; exact F).
  destruct (PointerItem.named os md ge x ord eb off op idx d p sig args size cells need results st locals cs _ m fuel n lw
    Valid Built Unique X Listed Act At Family Dec Value Global Find)
    as (Code & Free & Placed & Inside & Suffix & b' & q' & rest' & last & MemberB & InCall & Steps & Only & Pending & Site & Older & Exit & Window).
  set (call := mkCallSite (b_label b') (binding_of rc d) n args rest' (b_jump b')) in *.
  set (ins := RawCall (binding_of rc d) (Tmp q') args) in *.
  set (l := at_inst (fn x) last locals cs (b_label b') (ins::rest') (b_jump b') m fuel) in *.
  fold before in Steps,Pending.
  destruct (carry_path _ _ _ _ _ _ _ Valid Plain Reads Env Ready Path Steps) as [AtCall _].
  pose proof (replay_local _ _ _ _ _ _ _ Program Ready Replay Steps) as CallReplay.
  pose proof (extend_run _ _ _ _ _ _ Actual (OpenLocated.lift_run _ _ _ _ _ (local_run _ _ _ _ _ Steps))) as Reached.
  assert (AtFrame : active_frame w md os a c parent l u).
  { eapply keep_frame_local; [exact Ready|exact State| |reflexivity|reflexivity|reflexivity|intros loc Away; reflexivity].
    destruct (here _ _ _ _ _ _ _ _ State) as (pl & ctx & P & C & Body).
    exists pl,ctx. split; [exact P|]. split; [exact C|exact (ghost_body _ _ _ _ _ _ Only Body)]. }
  assert (Alive : SelectLocalState.live w md c l u).
  { unfold SelectLocalState.live,SelectLocalState.used_to in Live |- *.
    cbn [before l at_inst lc_frame lf_at SelectLocalState.remaining] in Live |- *.
    unfold pending_locals in Pending. cbn [before l at_inst lc_frame lf_at] in Pending.
    rewrite <- Pending in Live. exact Live. }
  unfold dynamic_packet in Input. rewrite !andb_true_iff in Input. destruct Input as [[_ Input] _].
  assert (Mixed : forallb (mixed_argument x) args = true).
  { rewrite forallb_forall in Input |- *. intros [k v] Hit. specialize (Input _ Hit). destruct k; try discriminate; simpl; auto. }
  destruct (packet_at_call w md os a ge false false Typed x c parent last locals cs b' [] ins rest' m fuel u args true X Ready AtFrame AtCall Mixed
    ltac:(intros tmp InT; now right) ltac:(intros; assumption)) as (xs & zs & Given).
  pose proof (SelectMixed.mixed_values _ _ _ _ _ _ _ _ ge Given) as Args.
  assert (Cut : PointerCut.cut (extra:=extra) raw V providers i D BufferedOrigin.ordinary c l call xs).
  { destruct (LiveRows.invocation (extra:=extra) raw locate units relocate V providers library provide marks i D c l call u Pass Program
      (proj1 (proj1 (ready_at _ _ _ Ready))) AtCall ltac:(destruct loader; [exact (ColdPointerCut.forget extra raw V providers i c l Reached)|exact Reached]) (ex_intro _ K (ex_intro _ ro Wait)) Alive Bank
      ltac:(exists ins; split; [reflexivity|right; now exists q'])) as [Start RestRows].
    exact (conj Start (conj Site (conj Args RestRows))). }
  destruct (item_facts _ _ X) as (Member & _ & Plan & Ctx & _). apply nth_error_In in Member.
  assert (Pm : lo_place lo (fn x) = placement_of x).
  { change (function_placement (Abi.module_symbols md) (fn x) = placement_of x).
    unfold function_placement. now rewrite Plan,Ctx. }
  assert (Home : dynamic_home (placement_of x) rc d).
  { pose proof (import_destination_spec _ _ Dest) as H. destruct d as [|[|] dst|]; contradiction || exact H. }
  rewrite <- Pm in Home,Aux.
  assert (Frame : frame_ready l).
  { destruct Control as (_ & Empty & Neg & _). split; [reflexivity|]. split; [exact Empty|]. split; [exact Neg|intros; discriminate]. }
  destruct Choices as [(j & f & Diff & Owner & _ & Link)|(OutsideN & Own & _ & NoLink)].
  2: { assert (Target : PacketPointer.classified raw V providers i D PacketPointer.outside T lw lw (Fn n)).
       { exists n. exact (conj eq_refl (conj eq_refl (conj InNames (conj Pin (conj Global (conj Good
           (conj OutsideN (conj Own (conj Find NoLink))))))))). }
       pose proof (Give _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Act Dec Target
         n lw ord eb off op idx d p args size cells need results eq_refl OutsideN Own Act Dec) as Grant.
       assert (Reply : match loader with None => True | Some _ => PointerFrames.answer (arms:=arms) (extra:=extra) raw locate V providers shared i D c BufferedOrigin.ordinary os x sig l call xs end).
       { destruct loader; [|exact I]. exact (Replies i D c _ Called (or_introl eq_refl) os x Built X On _ _ _ _ _ _ _ _ _ _ _ _ _ Act Dec l call xs eq_refl eq_refl Cut Own). }
       destruct (Z.eqb_spec sig (OutsideRow.object_tag (at_file V i) n)) as [Same|Miss].
       { pose proof Grant as (q0 & AtPC & Row).
         destruct (OutsideEvidence.hit raw locate V providers _ shared i q0 n lw sig _ _ Own Same Row) as (g & entry & key & Offer).
         pose proof (proj1 (Offer D call eq_refl eq_refl eq_refl)) as Ordinary.
         pose proof (PointerCut.outside_named_with raw V providers i locate units relocate library provide marks root first D c _ l call xs Gates Called Cut Ordinary) as Sources.
         pose proof Cut as (_ & _ & Values & Reserve & _). pose proof Called as (_ & _ & _ & Honest & _).
         rewrite Code in Placed.
         destruct loader.
         { destruct (OutsideDispatch.exact_pc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Act Dec AtPC) as [-> _].
         pose proof (OutsideDispatch.fixed_framed (extra:=extra) raw locate V providers i D shared (JointFamilies.abort arms) OpaqueService.disabled
           relocate os a route c before l call xs parent u (lowered x) x d ord off eb op p idx aux lw sig size need cells results
           Listing (fun line t => f_equal (fun r => SelectRun.leaves r line t) Policy) Reserve Sources Laws Program Honest AtCall CallReplay Origin Roots
           Frame Live Member Older Path Steps eq_refl eq_refl eq_refl eq_refl ltac:(intros; discriminate) Only Pending Pair Plan Ctx Framed Depth Home eq_refl Site Pin
           Family Act Dec X eq_refl Values Own Grant (proj1 (SelectRoutes.placed_split _ _ _ _ Placed)) Inside Slot Aux Machine Suffix
           (fun st' m' => conj (proj1 (Window st' m')) (ex_intro _ x (proj2 (Window st' m'))))
           LocalExit (fun f addr k => proj1 (Reply _ Pin) Same _ f addr k AtPC Row) Ready Outside State Back Trace) as Run.
         change (sig = OutsideRow.object_tag (at_file V i) (site_name call)) in Same.
         rewrite <- Same,Z.eqb_refl in Run. apply as_tree in Run.
         eapply settle_by; [|refine (track_by a route ge (fun _ => True) (Lift.recorded (extra:=extra) w L
           (inv_at_by w md os a ge true route (SelectIndirectRun.pending_names true d))) _ _ _ _ _ result result (fun _ _ _ _ _ h => h) _ I Actual)].
         - intros next0 h v _ [Y [[H Inv0] PathEnd]]. exists next0. split; [apply rt_refl|]. split; [exact Y|].
           destruct d as [[dest|dest]|r dest|e g0]; try (left; exact (conj (conj H Inv0) PathEnd)).
           right. split; [exact On|]. exists dest. exact (conj (conj H Inv0) PathEnd).
         - apply as_tree. exact Run. }
         set (F := ServiceBoundary.effect extra OpaqueService.disabled L).
         assert (Hist : ExitHistory.trace w F (call_memory c) (lc_mem l)).
         { refine (CallerOutside.history _ E F _ _ _ Trace). intros src s ys m0 o t H.
           exists []. apply ServiceOld.old_link. now split. }
         pose proof (OutsideDispatch.fixed (extra:=extra) raw locate V providers i D shared (JointFamilies.abort arms) OpaqueService.disabled
           relocate os a route c before l call xs parent u (lowered x) x d ord off eb op p idx aux lw sig size need cells results
           Listing (fun line t => f_equal (fun r => SelectRun.leaves r line t) Policy) Reserve Sources Laws Program Honest AtCall CallReplay Origin Roots
           Frame Live Member Older Path Steps eq_refl eq_refl eq_refl eq_refl ltac:(intros; discriminate) Only Pending Pair Plan Ctx Framed Depth Home eq_refl Site Pin
           Family Act Dec X eq_refl Values Own Grant (proj1 (SelectRoutes.placed_split _ _ _ _ Placed)) Inside Slot Aux Machine Suffix
           (fun st' m' => conj (proj1 (Window st' m')) (ex_intro _ x (proj2 (Window st' m'))))
           LocalExit Ready Outside State Back Hist) as Run.
         change (sig = OutsideRow.object_tag (at_file V i) (site_name call)) in Same.
         rewrite <- Same,Z.eqb_refl in Run. apply as_tree in Run.
         eapply settle_by; [|refine (track_by a route ge (fun _ => True) (Lift.recorded (extra:=extra) w L
           (inv_at_by w md os a ge true route (SelectIndirectRun.pending_names true d))) _ _ _ _ _ result result (fun _ _ _ _ _ h => h) _ I Actual)].
         - intros next0 h v _ [Y [[H Inv0] PathEnd]]. exists next0. split; [apply rt_refl|]. split; [exact Y|].
           destruct d as [[dest|dest]|r dest|e g0]; try (left; exact (conj (conj H Inv0) PathEnd)).
           right. split; [exact On|]. exists dest. exact (conj (conj H Inv0) PathEnd).
         - apply as_tree. refine (SelectRun.carry_path a F E _ _ result result _ _ _ _ _ _ before _ _ _ _
             (CallerOutside.silent extra L ge) _ (fun _ _ _ _ _ H => H) Run (rt_refl _ _ _)).
           intros next0 h v _ [Y [H Inv0]]. exact (conj Y (conj (CallerOutside.history _ F E _ _ (CallerOutside.silent extra L) H) Inv0)). }
       destruct Grant as (g & generic & key & _ & Row).
       refine (CallerOutside.run raw locate units relocate V providers library provide marks root first Gates evidence Linked Services i D LocalExit os a route
         c l call g generic key lw sig x aux _ ord eb off op idx d p size cells need results parent before u (lowered x) xs
         Listing Policy Called Cut Trace Laws Program Ready AtCall CallReplay Outside Origin State Back Roots _ Live Member Older Path Steps
         eq_refl eq_refl eq_refl eq_refl ltac:(intros; discriminate) ltac:(intros; discriminate) Only Pending Pair Plan Ctx Framed Depth Home Act Dec eq_refl
         Pin NoLink (Row D) ltac:(destruct loader; [exact (proj2 (Reply _ Pin) Miss g generic key (Row D))|exact I]) (not_eq_sym Miss) eq_refl Built X On Family Code Free Placed Unique Inside Slot Aux Machine Exit Actual).
       exact Frame. }
  refine (CallerBoth.run raw locate units relocate V providers library provide marks root first Gates Checks (Runtime os x On) evidence Reports OrdinaryExit Linked Services i D LocalExit os a route
    c l call j lw sig x aux _ ord eb off op idx d p size cells need results parent before u (lowered x) xs
    Listing Policy Called Cut _ Trace Laws Program Ready AtCall CallReplay Outside Origin State Back Roots _ Live Member Older Path Steps
    eq_refl eq_refl eq_refl eq_refl ltac:(intros; discriminate) ltac:(intros; discriminate) Only Pending Pair Plan Ctx Framed Depth Home Act Dec eq_refl
    Pin Diff Owner eq_refl Built X On Family Code Free Placed Unique Inside Slot Aux Machine Exit Suffix _ Actual).
  - intro Ordinary. destruct loader; [|exact I].
    exact (ColdPointerCut.sent extra raw V providers i D _ c l call xs
      (PointerChild.sender_with raw locate units relocate V providers root first i D c _ (fun _ => eq_refl) Called) Reached Cut Ordinary).
  - exact Frame.
  - intros store mem. split; [exact (proj1 (Window store mem))|exists x; exact (proj2 (Window store mem))].
Qed.
End Run.
