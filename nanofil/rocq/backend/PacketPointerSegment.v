(** A caller that received a packet can itself call through a pointer.
    We recover the pointer and its [[lower]] from the caller's frame.
    If the function check fails, we follow the machine to the error
    reporter. Only a successful check needs a rule for the target. *)
From Backend Require PacketPointer PacketReject SelectIndirectSetup SelectRoutes.
From Backend Require Import SelectAccessStep.
From Backend Require PacketLoads PacketShim SendCut PushPlan ImageWords RemoteSite OutsideRow.
From Backend Require Import Emit SelectPacket SelectFastSetup.
From Backend Require ColdRequest PointerMode Rows.
From Stdlib Require Import String List ZArith Bool Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Steps.
From Backend Require Import Asm Amd64Flow SelectTerms Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64ProcedureLoop
  Amd64File Amd64AuditCompiler Amd64StaticUsesLines Located LocatedAllocation SelectRep SelectStack
  SelectCall SelectRuntime SelectInv SelectRetained SelectInvoke SelectMoves SelectFragment
  SelectAdapterFrame SelectImport SelectImportLane SelectRouting SelectCrossEdge FunctionImage ImageViews
  Text SelectAuxSlot SelectTrack SelectLayout SelectCopy SelectLiveness SelectFamilies LocatedTyped
  EmitInst SelectDirect Amd64AuditInterface Amd64AuditWorld Amd64Survives SelectEntry SelectInstall
  SelectHomes SelectWire SelectReservation SelectWindows SelectDriver.
From Backend Require SelectSuspended SelectMixed BufferedOrigin Lift ExitHistory DirectManifest
  NextChoice JointFamilies JointInvariant LibraryOffer SelectDynamicForm SelectGenericSetup
  SelectFastWindow SelectFastForm SelectReservation.
From Backend Require AdapterCases AdapterExit BufferedBase BufferedInvoke BufferedCut BufferedLet BufferedPush
  FixedSender BufferEntry Ledger SharedExit PacketRoot RootCut Rows PointerClass Sites
  Inventory ImageEnvironment Indirect SelectRejected SelectRun OpenLocated.
From Backend Require Import Amd64Compiled Amd64Labels SelectReturn SelectFile SelectDriver.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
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
Let pol (loader : option ColdRequest.snapshot) evidence how := policy_of (PointerMode.mode (loader:=loader) (extra:=extra) raw V providers ptr locate units relocate root first evidence Linked Services i D how).
Let A := files i.
Let ge := env A.
Let md := program A.
Let lo := layout_of md.
(** The site supplies its own row test and outside test. Once the
    pointer has passed the check, only the selected branch needs to
    grant that target at this instruction. *)
Local Abbreviation lines := (list (list (list line))).
Definition current (checked loaded : ImageEnvironment.table -> lines -> plan_item -> Prop)
    (grant : PacketPointer.target_kind -> ImageEnvironment.table -> lines -> plan_item -> Z -> Values.cap -> Prop) :=
  forall os x, force_pieces (module_code_allocated md) = Some os -> In x (items md) -> ptr i os x = true ->
  exists T row outside, Indirect.registry raw V providers T /\
    (forall n, function_lower (shared_world V) n = ImageEnvironment.lower T n) /\
    RemoteSite.check_by raw V providers locate marks T i row outside os x = true /\
    Indirect.clear raw V providers i x /\ checked T os x /\ loaded T os x /\
    forall kind addr lw cap ord eb off op idx d p sig args size cells need results,
      action x = Instruction ord eb off op ->
      SelectDynamicForm.decode op = Some (idx,d,p,sig,args,size,cells,need,results) ->
      PacketPointer.classified raw V providers i D kind T addr lw cap -> grant kind T os x sig cap.

Section History.
Context {loader : option ColdRequest.snapshot}.
Let E := Rows.effect loader extra L.
Lemma segment_with evidence checked loaded grant (All : built (files i)) (Supply : current checked loaded grant)
    (Run:forall kind, PacketPointer.instruction_with (loader:=loader) (extra:=extra) (arms:=arms) raw locate units relocate V providers root first Linked Services i D
      evidence checked (grant kind) loaded kind) c how os :
  JointInvariant.entry_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first i D c how ->
  BufferedOrigin.buffered c = true -> force_pieces (module_code_allocated md) = Some os ->
  forall (a:addresses (rt A) (output_lines os)) (route:routing a),
    A = File md (output_lines os) (rt A) a ge (table A) -> policy_of route = pol loader evidence how ->
    forall x l pc u inner, site os md x l pc -> cuts os md pc = true -> SelectRouting.reaches route c pc u -> item_start os md pc ->
    BufferedInvoke.indexed (how:=how) w md os a ge inner E route c l pc u -> ptr i os x = true ->
    run_by route (OutsideStep:=E) BufferEntry.owned (BufferedBase.checked E w ge) ge lo (cuts os md)
      (PacketShim.post os md c (BufferedBase.state w md os a how E ge route c [])
        (ptr i os x = true) (BufferedBase.either w md os a how E ge route c)) c false l pc u.
Proof.
  intros Entry Test Built a route Listing Policy x l pc u base (X & Fn & Listed & Match) Cut Reach AtStart Inv On.
  destruct (Supply os x Built X On) as (T & row & outside & Reg & Low & Check & Clean & Checked & Load & Give).
  destruct (RemoteSite.inventory_by raw V providers locate marks T i row outside os x Reg Check) as (Ok & _ & Coverage & _).
  pose proof Ok as Family. unfold fam_dynamic_for,SelectDynamicForm.admits in Ok.
  destruct (action x) as [| |ord eb off op| |] eqn:Act; try discriminate.
  destruct (SelectDynamicForm.decode op) as [[[[[[[[[idx d] p] sig] args] size] cells] need] results]|] eqn:Dec; [|discriminate].
  unfold matches in Match. rewrite Act in Match.
  destruct All as (_ & _ & (_ & _ & _ & Unique) & _). fold files A in Unique. rewrite Listing in Unique.
  pose proof (proj1 Inv) as [Facts _ _ Program Path _ Back Anchor _ Phase Roots LiveState _].
  destruct Phase as [[_ Phase]|[Suffix _]].
  2: { destruct AtStart as (y & Y & Eq). rewrite Eq in Suffix. now elim (fresh_cut md os Built y Y). }
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ Test Facts Anchor) as Setup.
  pose proof (BufferedBase.public _ _ _ _ Setup) as Ready.
  pose proof (BufferedBase.member _ _ _ Ready) as Public.
  destruct Phase as [inner fr st cs fuel pc u Fr _ _ _ _|l pc u Control [s State] Start|l pc u caller dest Resume [Frame (pop & Room & Window & Pending)] _|].
  4: { contradiction. }
  { unfold call_frame in Fr. destruct (_ <? List.length (fn_params (call_function inner)))%nat; [discriminate|]. destruct (fn_blocks (call_function inner)); [discriminate|].
    injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _). }
  2: { destruct AtStart as (y & Y & Eq). rewrite Eq in Resume. now elim (fresh_cut md os Built y Y). }
  destruct l as [[f st locals doom pt] cs m fuel]. pose proof Control as (Doom & Local & Neg & _).
  cbn [lc_frame lf_fn lf_locals lf_doomed lf_at] in Fn,Match,Doom,Local. subst f doom.
  destruct pt as [|label0 [pred|]|]; try contradiction. destruct Match as [[-> At]|[Bad _]].
  2: { pose proof (SelectDynamicForm.decode_spec _ _ _ _ _ _ _ _ _ _ Dec) as (Form & HasFast & Channel). subst op.
       destruct (SelectFastWindow.emitted_fast _ _ _ _ _ _ _ _ _ _ _ _ _ Act HasFast) as [middle Code].
       exfalso. eapply (SelectFastWindow.trailing_label os md x pc _ _ Built X Start); [rewrite Code,!app_assoc; repeat rewrite app_comm_cons; rewrite !app_assoc; reflexivity|exact Bad]. }
  destruct (nth_error _ _) as [b|] eqn:B; [|discriminate]. apply andb_true_iff in Ok as [_ Ok].
  destruct (slot _ _) as [aux|] eqn:Slot; [|discriminate]. destruct (Abi.call_signature _ _) eqn:Signature; [|discriminate].
  rewrite !andb_true_iff,Z.eqb_eq in Ok.
  destruct Ok as [[[[[[[[[[[[[[Framed Depth] Dest] Input] Pointer] Aux] Source] _] _] _] Dispatch] _] _] Single] _].
  pose proof Program as (Valid & Plain & Reads & Env).
  pose proof At as (block & pre & group & post & Block & Alloc & Align & Prefix & Pick & Point & _).
  rewrite B in Block. injection Block as <-.
  destruct (SelectFastForm.source_spec _ _ _ _ _ Source) as (q & rest & Tail & Ghost & MemberQ & Real).
  pose proof (SelectDynamicForm.decode_spec _ _ _ _ _ _ _ _ _ _ Dec) as (Form & HasFast & Channel). subst op.
  set (op := SelectDynamicForm.dispatch idx d p sig args size cells need results) in *.
  destruct (SelectFastWindow.fast_source _ _ _ _ _ _ _ _ _ _ _ _ _ Align Prefix Pick eq_refl Real Tail)
    as (lead & Src & Skip & Rest).
  rewrite Src,<- app_assoc in Point. cbn [app] in Point. rewrite <- Rest in Point. injection Point as -> -> ->.
  set (rc := context x) in *. set (rawcall := RawCall (binding_of rc d) (Tmp q) args) in *.
  set (check := Let q F CheckFunction [Tmp p]) in *.
  pose proof (local_locations ge lo [] (fn x) st locals cs (b_label b) lead (check::rawcall::rest) (b_jump b) m fuel Skip) as Loc.
  pose proof Roots as (K & ro & arrays & Heap & _ & [Active _] & Wait & _).
  destruct (carry_path_member _ _ _ _ _ _ Valid Plain Reads Env Public Path Loc) as (AtCheck & _ & Keep).
  assert (Current : demands w md K m ro u (mkLFrame (fn x) st locals None (Exec (b_label b) (check::rawcall::rest) (b_jump b))) (get_reg S64 RBP u) []).
  { intros n ptr0 Class Need0 Free Read0 offset0 Slot0. destruct (Keep n Need0 Class Free offset0 Slot0) as [Prev Same].
    exact (Active n ptr0 Class Prev Free Read0 offset0 Slot0). }
  destruct (pair_at w md true false x s st locals cs (b_label b) (check::rawcall::rest) (b_jump b) m fuel u (Tmp p) X Pointer
    (here _ _ _ _ _ _ _ _ State) (BufferedLet.typed _ _ _ _ _ how Program Facts AtCheck) ltac:(intros tmp [= <-]; now left))
    as (addr & lw & cap & Pair & Read & Wide & Root).
  assert (Small : wrap S64 addr = addr).
  { destruct Pair as [H _]. destruct (nm_find _ _) in H.
    - rewrite H. apply wrap_wrap.
    - destruct H as (e & _ & _ & ->). apply wrap_small,read_at_range. }
  specialize (Read ge). rewrite Small in Read.
  assert (Value : Term.lookup p (view (lo_place lo (fn x)) st) = Some (WPtr (mkPtr addr cap))).
  { unfold value_x in Read. destruct (Term.lookup _ _); exact Read. }
  specialize (Root K ro Current).
  pose proof (PointerClass.classify_by raw V providers T i D K m ro u lw cap addr Reg Low Coverage Root) as Choice.
  destruct (item_facts _ _ X) as (_ & _ & Plan & Ctx & _).
  destruct (here _ _ _ _ _ _ _ _ State) as (pl' & rc' & P & C & Body).
  change (Abi.lower_function (Abi.module_symbols md) (fn x) = Some pl') in P. rewrite Plan in P. injection P as <-.
  change (allocated_context (Abi.module_symbols md) (fn x) (lowered x) = Some rc') in C. rewrite Ctx in C. injection C as <-.
  pose proof (SelectInv.area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area. pose proof (body_frame _ _ _ _ _ Body) as Frame.
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & _).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (Top & Limit & _).
  destruct (BufferedPush.call_space _ _ _ _ _ _ _ _ _ Setup Back Chain Frame Area Framed
    (entry_aligned _ _ _ _ _ _ _ _ State) Depth) as (Range & Floor & _).
  pose proof (BufferedBase.private_root _ _ _ _ Setup) as (Below & _ & _ & Lim & _).
  pose proof (Clean ord eb off op idx d p sig args size cells need results
    D c st locals cs _ m fuel s u addr lw cap K ro Act At Dec Path Pair Value Root) as Clear.
  destruct Choice as [Opaque|[[Bad Globals]|(n & Eq & Addr & InNames & Pin & Global & Good & Choices)]].
  { exact (False_rect _ (Clear Opaque)). }
  { pose proof Entry as (_ & _ & _ & Honest & _).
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
    refine (PacketReject.reject_run (OutsideStep:=E) w md os x a ge route c s _
      (at_inst (fn x) st locals cs (b_label b) (check::rawcall::rest) (b_jump b) m fuel) u p addr lw cap K ro arrays _ _ Clear Built Unique X Dispatch Honest Ready
      (PacketLoads.loads_run (BufferedBase.local E w ge) w md os x a ge c base how s _ _ u p addr lw _
        Setup Anchor State Area (proj1 Frame) Pair (local_run _ _ _ _ _ Loc)) ltac:(lia) Pair _ Root
      ltac:(intros _; exists p,addr; split; [reflexivity|exact Value]) Globals Bad (local_run _ _ _ _ _ Loc)
      (SelectRejected.failed_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Value Bad) (proj1 (SelectRoutes.placed_split _ _ _ _ Here)) _).
    - destruct Heap. constructor; assumption.
    - intros h H. rewrite length_app in H. fold rc in H. apply Inside. lia. }
  assert (PickKind : exists kind, PacketPointer.classified raw V providers i D kind T addr lw cap).
  { destruct Choices as [Same|[Cross|Outside]].
    - exists PacketPointer.same,n. now repeat split; try assumption; try apply Same.
    - exists PacketPointer.cross,n. now repeat split; try assumption.
    - exists PacketPointer.outside,n. now repeat split; try assumption; try apply Outside. }
  destruct PickKind as [kind Picked].
  enough (Branch : run_by route (OutsideStep:=E) BufferEntry.owned (BufferedBase.checked E w ge) ge lo (cuts os md)
    (let ordinary := BufferedBase.either w md os a how E ge route c in
     match kind with
     | PacketPointer.same => PacketShim.post os md c (BufferedBase.state w md os a how E ge route c []) (ptr i os x = true) ordinary
     | _ => ordinary end) c false (mkLConfig (mkLFrame (fn x) st locals None
       (Exec (b_label b) (lead ++ check::rawcall::rest) (b_jump b))) cs m fuel) (start os x) u).
  { destruct kind; [exact Branch|now apply PacketShim.lift|now apply PacketShim.lift]. }
  refine (Run kind c how os a route x ord eb off op idx d p sig args size cells need results st locals cs _ m fuel base s u T addr lw cap K ro arrays _
    Listing Policy Entry Test Built Unique X Listed Act At Dec On Checked
    (Give kind addr lw cap ord eb off op idx d p sig args size cells need results eq_refl Dec Picked)
    Reg Low Load Family Inv Control State Reach Cut Setup _ Pair Value Loc eq_refl _ _ Root Picked _ _).
  - lia.
  - intros _. exists p,addr. now split.
  - destruct Heap. constructor; assumption.
  - intro Bad. exact (SelectRejected.failed_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Value Bad).
  - exact (PacketLoads.loads_run (BufferedBase.local E w ge) w md os x a ge c base how s _ _ u p addr lw _
      Setup Anchor State Area (proj1 Frame) Pair (local_run _ _ _ _ _ Loc)).
Qed.

End History.
Definition segment_by := @segment_with None.
Lemma legacy : current (fun T os x => Sites.full raw V providers locate marks T i os x = true)
    (fun T _ _ => ImageWords.targets raw locate V providers marks T ptr)
    (fun _ T _ x _ _ => Indirect.outside (extra:=extra) raw locate V providers T (JointFamilies.abort arms) i x).
Proof.
  intros os x Built X On. pose proof Gates as (_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Need) & _).
  destruct (Need (ex_intro _ i (ex_intro _ os (ex_intro _ x On)))) as (T & _ & Reg & Low & Load & Full).
  destruct (Full i os x On) as (Check & Give & Clear).
  exists T,(Sites.row raw V providers locate marks i),(OutsideRow.misses (at_file V i) T).
  refine (conj Reg (conj Low (conj Check (conj Clear (conj Check (conj Load _)))))).
  intros. exact Give.
Qed.

Definition segment := segment_by (PushPlan.actual (extra:=extra) raw V providers) _ _ _ (proj1 Gates i) legacy.
End Run.
