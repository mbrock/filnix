(** The active caller reads a function pointer before it chooses a call sequence. A target in the same file
    needs a local proof. Other targets either cross a file boundary, enter a library adapter or fail the
    pointer check. *)

From Stdlib Require Import String List ZArith Lia Relations Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Semantics ExternalMachine.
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
Import ListNotations.
Local Open Scope Z_scope.
Section Run.
Context {extra : list Values.ptr}.
Context {count:nat} {arms:JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Context (raw:id -> file) (locate:Z -> option (id * nat)) (units:id -> nat) (relocate:id -> string -> option Z)
  (V : @views count) (providers:list (name * id)) (library:id -> LibraryOffer.manifest) (provide:id -> name -> bool)
  (marks:id -> bool) (root:id) (first:function_call).
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Hypothesis Gates : JointFamilies.BeforeRows (extra:=extra) arms raw locate units relocate V providers library provide marks root first.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Variable i : id.
Variable D : footprint.
Let w := active_world V i D.
Let ptr := JointFamilies.ptr arms.
Let pol := policy_of (JointInvariant.mode (extra:=extra) ptr raw locate units relocate V providers root first Linked Services i D BufferedOrigin.ordinary).
Let A := files i.
Let ge := env A.
Let md := program A.
Let lo := layout_of md.
Let E := LinkedIR.E_link_roots extra L.
Local Open Scope string_scope.
Local Open Scope list_scope.
Theorem active {result:FileCall.exit_contract} (LocalExit:SelectCall.local_exit result) os (a:addresses (rt A) (output_lines os)) (route:routing a)
    c x ord eb off op idx d p sig args size cells need results st locals cs pt m fuel parent u :
  let before := mkLConfig (mkLFrame (fn x) st locals None pt) cs m fuel in
  let pc := start os x in
  A = File md (output_lines os) (rt A) a ge (table A) -> policy_of route = pol ->
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers root first i D c BufferedOrigin.ordinary ->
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
    SelectDynamicForm.path_facts md sig args (Abi.result_ret (binding_of (context x) d)) n g) \/
          run_by route (OutsideStep:=E) FileCall.owned result ge lo (cuts os md)
            (rep os md (fun d last h v =>
              tracking E md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_by w md os a ge true route)) d last h v \/
              ptr i os x = true /\ exists dest,
                tracking E md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_at_by w md os a ge true route [dest])) d last h v)) c false before pc u.
Proof.
  intros before pc Listing Policy Called Laws Built Unique X Listed Act At Dec On [[Trace Inv] [_ Actual]] Control State Machine.
  pose proof Gates as (All & _ & _ & _ & _ & _ & _ & ((Pass & _) & _ & _ & _ & Need) & _).
  destruct (Need (ex_intro _ i (ex_intro _ os (ex_intro _ x On)))) as (T & _ & Reg & Low & Load & Full).
  pose proof (proj1 (Full i os x On)) as Checked. pose proof Checked as Ok.
  unfold Sites.full,Sites.check,Sites.site_ok in Ok. do 5 apply andb_true_iff in Ok as [Ok _].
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
  pose proof (proj2 (proj2 (Full i os x On)) ord eb off op idx d p sig args size cells need results
    D c st locals cs _ m fuel parent u addr lw cap K ro Act At Dec Path Pair Value Root) as Clear.
  pose proof (PointerClass.operand V i D K m ro u lw cap Root Clear) as NotOpaque.
  destruct (PointerClass.classify raw V providers locate marks T i os x D K m ro u lw cap addr Reg Low Checked Root)
    as [[Opaque _]|[[Bad Globals]|(n & Eq & Addr & InNames & Pin & Global & Good & Choices)]].
  { now destruct (NotOpaque lw Opaque). }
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
      (at_inst (fn x) st locals cs (b_label b) (check::rawcall::rest) (b_jump b) m fuel) u p addr lw cap K ro arrays _ _ NotOpaque Built Unique X Dispatch Honest Ready
      State Area (proj1 Frame) ltac:(lia) Pair _ Root ltac:(intros _; exists p,addr; split; [reflexivity|exact Value]) Globals Bad Reach
      (SelectRejected.failed_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Value Bad) (proj1 (SelectRoutes.placed_split _ _ _ _ Here)) _).
    - destruct Heap. constructor; assumption.
    - intros h H. rewrite length_app in H. fold rc in H. apply Inside. unfold pc in *. lia. }
  subst cap addr.
  destruct Choices as [[Own (g & Find)]|Choices].
  { left. exists n,lw,g. split; [exact Pair|]. split; [exact Value|]. split; [exact Pin|]. split; [exact Global|].
    split; [exact Own|]. split; [exact Find|].
    pose proof Checked as Rows. unfold Sites.full,Sites.check,Sites.site_ok in Rows.
    do 2 apply andb_true_iff in Rows as [Rows _]. apply andb_true_iff in Rows as [_ Rows].
    rewrite Act,Dec in Rows. cbv zeta in Rows. fold rc in Rows. rewrite Signature in Rows. apply andb_true_iff in Rows as [_ Rows].
    apply forallb_forall with (x:=n) in Rows; [|exact InNames].
    destruct (PointerLocal.resolve raw locate V providers marks T ptr i os x _ args sig n lw g D (All i)
      (conj Built (conj X (conj On Checked))) Load Rows ltac:(rewrite <- Low; exact Pin) Own Find) as (Dir & Facts & _). now split. }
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
      (proj1 (proj1 (ready_at _ _ _ Ready))) AtCall Reached (ex_intro _ K (ex_intro _ ro Wait)) Alive Bank
      ltac:(exists ins; split; [reflexivity|right; now exists q'])) as [Start RestRows].
    exact (conj Start (conj Site (conj Args RestRows))). }
  destruct (item_facts _ _ X) as (Member & _ & Plan & Ctx & _). apply nth_error_In in Member.
  assert (Pm : lo_place lo (fn x) = placement_of x).
  { change (function_placement (Abi.module_symbols md) (fn x) = placement_of x).
    unfold function_placement. now rewrite Plan,Ctx. }
  assert (Home : dynamic_home (placement_of x) rc d).
  { pose proof (import_destination_spec _ _ Dest) as H. destruct d as [|[|] dst|]; contradiction || exact H. }
  rewrite <- Pm in Home,Aux.
  destruct Choices as [(j & f & Diff & Owner & _ & Link)|(OutsideN & _ & _ & NoLink)].
  2: { pose proof (proj1 (proj2 (Full i os x On))) as Service. unfold Indirect.outside in Service. rewrite Act,Dec in Service.
       destruct (Service n lw OutsideN) as (g & arm & generic & key & _ & Route & Row).
       unfold OutsideRow.route in Route. destruct (Z.eqb_spec sig (OutsideRow.object_tag (at_file V i) n)) as [Same|Miss]; [discriminate|].
       destruct arm.
       refine (CallerOutside.run raw locate units relocate V providers library provide marks root first Gates Linked Services i D LocalExit os a route
         c l call g generic key lw sig x aux _ ord eb off op idx d p size cells need results parent before u (lowered x) xs
         Listing Policy Called Cut Trace Laws Program Ready AtCall CallReplay Outside Origin State Back Roots _ Live Member Older Path Steps
         eq_refl eq_refl eq_refl eq_refl ltac:(intros; discriminate) ltac:(intros; discriminate) Only Pending Pair Plan Ctx Framed Depth Home Act Dec eq_refl
         Pin NoLink (Row D) (not_eq_sym Miss) eq_refl Built X On Code Free Placed Unique Inside Slot Aux Machine Exit Actual).
       destruct Control as (_ & Empty & Neg & _). split; [reflexivity|]. split; [exact Empty|]. split; [exact Neg|intros; discriminate]. }
  destruct (CallerTag.split raw locate V providers marks _ ptr i D os x ord eb off op idx d p sig size cells need results call j lw
    Need On Act Dec eq_refl Pin Diff Owner Find) as [Zero _].
  change (SelectReservation.reservation (Abi.fast_args args) = 0) in Zero. rewrite Zero in Window.
  refine (CallerBoth.run raw locate units relocate V providers library provide marks root first Gates Linked Services i D LocalExit os a route
    c l call j lw sig x aux _ ord eb off op idx d p size cells need results parent before u (lowered x) xs
    Listing Policy Called Cut Trace Laws Program Ready AtCall CallReplay Outside Origin State Back Roots _ Live Member Older Path Steps
    eq_refl eq_refl eq_refl eq_refl ltac:(intros; discriminate) ltac:(intros; discriminate) Only Pending Pair Plan Ctx Framed Depth Home Act Dec eq_refl
    Pin Diff Owner eq_refl Built X On Code Free Placed Unique Inside Slot Aux Machine Exit Suffix _ Actual).
  - destruct Control as (_ & Empty & Neg & _). split; [reflexivity|]. split; [exact Empty|]. split; [exact Neg|intros; discriminate].
  - intros store mem. split; [exact (proj1 (Window store mem))|exists x; exact (proj2 (Window store mem))].
Qed.
End Run.
