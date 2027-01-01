(** A fixed caller can reach another file directly when the provider
    exports a matching fast entry. We follow the argument moves to
    that call and the result moves back to the next instruction. *)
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
From Backend Require FastStatic FastOffer FastCross LiveRows.
From Nanofil Require Import Identity.
From Backend Require SelectLiveness.
From Backend Require ColdCarry ColdRequest JointPolicy JointReceipt MarkRoute ChosenCall FixedPolicy ServicePrefix ServiceCallerCuts.
Lemma project {linked} effect (Erase : LinkedIR.includes effect linked) md ge c l :
  open_reached effect md ge c l -> open_reached linked md ge c l.
Proof.
  intros (fuel & initial & first0 & Neg & Start & Steps). exists fuel,initial,first0.
  split; [exact Neg|]. split; [exact Start|]. clear Start. induction Steps.
  - apply rt_step. destruct H; [now apply located_core|].
    eapply located_import; [eassumption|eassumption|eassumption|apply Erase; eassumption|eassumption..].
  - apply rt_refl.
  - eapply rt_trans; eassumption.
Qed.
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
Hypothesis Exit : SendCut.ordinary_by raw V providers effect evidence.
Hypothesis Report : JointReceipt.report_with (extra:=extra) (loader:=loader) raw locate units relocate V providers root first effect.
Hypothesis Pop : JointFamilies.Pop (extra:=extra) raw V providers.
Variable i : id.
Variable D : SelectRuntime.footprint.
Variable c : function_call.
Hypothesis DirectRow : JointFamilies.DirectRow_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first i D c BufferedOrigin.ordinary.
Let A := files i.
Let w := ImageViews.active_world V i D.
Let md := program A.
Let ge := env A.
Let sy := Abi.module_symbols md.
Let lo := layout_of md.

(** The checked item identifies the call. Its position in the running
    function gives us the caller's live objects and return address. *)
Theorem row_by : JointInvariant.entry_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first i D c BufferedOrigin.ordinary ->
  SelectRuntime.ready w md c -> forall os (a:addresses (rt A) (output_lines os)) (mode:routing a),
  force_pieces (Regs.module_code_allocated md) = Some os -> A = File md (output_lines os) (rt A) a ge (table A) ->
  policy_of mode = policy_of (JointPolicy.mode (private:=extra) raw locate units relocate V providers i D BufferedOrigin.ordinary (FixedPolicy.policy (extra:=extra) loader raw locate units relocate V providers root first i D (JointFamilies.ptr arms) evidence) Linker (Services i)) ->
  forall x l pc u, Joint.outside md x = true -> resumes os md x = [] ->
  PacketChoice.route raw locate units relocate V providers library i x = true ->
  (exists n sig d args j pair, request x = Some (n,sig,d,args) /\ owner n = Some j /\ SelectRuntime.fast_object (ImageViews.shared_world V) n = Some pair) ->
  site os md x l pc -> cuts os md pc = true -> reaches mode c pc u ->
  let state := tracking effect md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_by w md os a ge true mode)) in
  state c l pc u -> forall post : function_call -> lconfig -> nat -> machine -> Prop,
  (forall here, SelectLiveness.local_path ge lo [] l here -> forall next, ServicePrefix.edge_by md ge effect here next ->
    open_lstep effect ge lo here next /\ (forall j v, Lift.recorded (extra:=extra) w L (inv_by w md os a ge true mode) c next j v -> post c next j v)) ->
  run_by mode (OutsideStep:=effect) FileCall.owned (ReturnCut.result_by (Gimso.ir_runs (FixedPolicy.effect loader extra L)) w ge) ge lo
    (cuts os md) (rep os md post) c false l pc u.
Proof.
  intros Entry Fixed os a mode Built Listing Policy x l pc u Passed NoResume Test
    (n0 & sig0 & d0 & args0 & j & pair & Req & Own & Obj)
    (X & Fn & List & Match) Cut Machine tracked [[Before Inv] [_ Actual]] output_state Carry.
  pose proof Gates as (All & _ & _ & _ & Laws & _ & _ & (Pass & _) & _). pose proof (All i) as Good.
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
  destruct tag as [sig|r k]; [|unfold request in Req; rewrite Act,Dec in Req; discriminate].
  assert (Request : request x = Some (name,sig,binding_of (context x) d,args)).
  { unfold request. now rewrite Act,Dec. }
  rewrite Request in Req. injection Req as <- <- <- <-.
  apply named_spec in Dec. destruct (unmark_spec op (context x) (eb_label eb)) as [Lines Count].
  rewrite Dec in Lines,Count.
  apply andb_true_iff in Ok as [_ Ok]. rewrite !andb_true_iff,Z.eqb_eq in Ok. destruct Ok as [[[[[[[Kind Linked] Depth] Dest] Input] Source] Room] Check].
  set (rc := context x) in *. set (res := binding_of rc d) in *.
  set (target := SelectOutsideForm.target name sig) in *.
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
  destruct (Abi.call_signature _ _) as [sig0actual|] eqn:Sig; [|discriminate]. rewrite Built,!andb_true_iff,Z.eqb_eq in Check.
  destruct Check as [[[Safe Eq] Thunk] Generic]. subst sig0actual.
  destruct (SelectOutsideForm.thunk_spec _ _ _ _ _ Thunk) as (Getter & entry & exit & Target & NoEntry & Out & Setup & Fast & End).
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
  destruct (FastStatic.resolve raw locate units relocate V providers library i D x site sig pair j Request Test Own Obj External)
    as (binding & other & point & dst & Row & TargetAt & Named & Ret & Params & Impl & Object & Route & Link & Found).
  assert (Alive : SelectLocalState.live w md c atcall u).
  { unfold SelectLocalState.live,SelectLocalState.used_to in Live |- *. cbn [atcall lc_frame lf_at SelectLocalState.remaining] in Live.
    rewrite (SelectFragment.skip_declarations _ _ Skip) in Live. exact Live. }
  pose proof (extend_run _ _ _ _ _ _ Actual (OpenLocated.lift_run _ _ _ _ _ (local_run _ _ _ _ _ Loc))) as Reached.
  assert (Waiting : exists K ro, SelectRetained.caller_demands w md c atcall u K ro).
  { destruct Roots as (K & ro & arrays & _ & _ & _ & Wait & _). now exists K,ro. }
  pose proof (LiveRows.caller (extra:=extra) raw locate units relocate V providers library provide marks i D c atcall site xs u Pass
    Program (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))) AtCall (project effect (FixedPolicy.erase loader extra L) md ge c atcall Reached) Waiting Alive Bank eq_refl
    (SelectMixed.mixed_values _ _ _ _ _ _ _ _ ge Given)) as CallCut.
  destruct (SendCut.live_with (extra:=extra) (loader:=loader) raw V providers i locate units relocate root first D c _ atcall site xs (SendCut.named_image_with raw V providers _ _ _ _ _ _ _ _ Gates) Entry CallCut TargetAt)
    as (_ & _ & Susp).
  refine (DirectCall.setup_with_locals (OutsideStep:=effect) w md os a ge c (rep os md output_state) mode (ReturnCut.local_by (Gimso.ir_runs (FixedPolicy.effect loader extra L)) w ge)
    s u (start os x) (fn x) st locals (b_label b) lead rest (b_jump b) cs m fuel (lowered x) rc d name target args xs zs
    Inv State Skip Member Plan Ctx Linked Depth Room Given Len Here _ _ _).
  { intros; apply Quiet; lia. }
  { now rewrite Len. }
  intros p v Resume Range Space Packet Bound Line Open.
  refine (FastCross.cross (extra:=extra) raw i V providers D effect (FixedPolicy.erase loader extra L) md os a ge (table A) c mode output_state atcall
    (mkCallSite (b_label b) res name args rest (b_jump b)) binding xs zs s u (lowered x) rc d sig target p v _ _
    Listing _ Honest Inv (Carry atcall Loc) Before Susp Bank AtCall
    (replay_local w md ge c _ _ [] Program Ready Replay Loc) _ Alive (fun _ _ H => H) (Laws i) State' eq_refl Member Older Plan Ctx Linked Depth Home eq_refl
    _ Row External Named Ret Params Sig eq_refl Impl Given _ eq_refl Range (fun _ _ H => H) Space Packet Bound Line _ Open _ _ _).
  - intros F thread D' Ask. assert (Push : FileCuts.pushable files i p v).
    { unfold FileCuts.pushable. fold A. rewrite Listing. destruct Packet as (_ & _ & _ & _ & _ & _ & _ & _ & Low & Page & _). auto. }
    pose proof (BufferedEvent.fixed _ _ _ Ready) as Buf.
    assert (Send : BufferedOrigin.direct_ask w A c BufferedOrigin.ordinary site binding xs m p v F thread D' target).
    { unfold BufferedOrigin.direct_ask. cbn zeta. rewrite BufferedOrigin.fast_fixed by exact Buf. exact Ask. }
    assert (Sent : ChosenCall.sent extra (FixedPolicy.keep loader) raw V providers i BufferedOrigin.ordinary c site xs m).
    { intro K. exists atcall. split.
      - apply ColdCarry.ordinary. unfold effect,FixedPolicy.effect in Reached. now rewrite K in Reached.
      - exact (conj (or_introl (conj eq_refl (conj eq_refl TargetAt))) (conj (proj1 (proj2 (proj2 CallCut))) eq_refl)). }
    pose proof (FastOffer.chosen (extra:=extra) (loader:=loader) raw locate units relocate V providers root first Pop evidence (FixedPolicy.keep loader) effect (FixedPolicy.erase loader extra L) Exit Report
      (SendCut.named_image_with raw V providers _ _ _ _ _ _ _ _ Gates) i D c _ other point atcall site binding xs p v F thread D' target
      (ltac:(intros h Edge Need; right; destruct Gates as (Good0 & _ & _ & _ & _ & Scan & _ & Pass0 & Routed & _); exact (MarkRoute.predecessor raw locate units relocate V providers library provide marks (JointFamilies.dyn arms) (JointFamilies.local arms) Routed (proj1 Pass0) Scan Good0 i h Edge Need))) DirectRow CallCut Sent Send TargetAt Found Route Link Push) as Offer.
    pose proof (ImageRoutes.redirect files locate units relocate i Linker (ins0 "call" [sym target]) v target other point eq_refl Route) as Foreign.
    rewrite Policy. destruct Link as [Hit [Dst _]]. split; [now rewrite Dst|]. split; [now rewrite Dst|]. split.
    + change (ImagePolicy.leaves files locate relocate i (ins0 "call" [sym target]) v = true). unfold ImagePolicy.leaves. now rewrite Foreign.
    + apply (FixedPolicy.previous (extra:=extra) loader raw locate units relocate V providers root first i D (JointFamilies.ptr arms) evidence BufferedOrigin.ordinary). left. right. exists other,point. split; [exact Foreign|]. split; [exact Push|]. split.
      * split; [left; left; now exists target|]. split; [intros|intros [Bad|Bad]]; discriminate.
      * unfold BufferedOrigin.lender in Offer. rewrite Buf,<-Dst in Offer. fold owner files A in Offer. rewrite Listing in Offer. exact Offer.
  - split; [reflexivity|]. split; [exact Local|]. split; [exact Neg|intros; discriminate].
  - destruct TargetAt as (Missing & Global & Free). repeat split; assumption.
  - intros K ro Active. exact (proj2 (proj2 (SelectPollPath.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env Ready Path Loc Active))).
  - unfold target; congruence.
  - rewrite <- Resume,Len. split; [exact Moves|]. intros k H. apply Quiet. cbn [site_args] in H.
    unfold SelectImportPacket.import_pop in H. unfold SelectCall.continuation in Len. lia.
  - rewrite <- Resume,Len; exact Done.
  - rewrite <- Resume,Len. intros; apply Next; reflexivity.
Qed.

Section Cut.
Hypothesis EntryPoint : JointInvariant.entry_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first i D c BufferedOrigin.ordinary.
Hypothesis Ready : SelectRuntime.ready w md c.
Context (os : list (list (list line))) (a : addresses (rt A) (output_lines os)) (mode : routing a).
Hypothesis Built : force_pieces (Regs.module_code_allocated md) = Some os.
Hypothesis Listing : A = File md (output_lines os) (rt A) a ge (table A).
Hypothesis Policy : policy_of mode = policy_of (JointPolicy.mode (private:=extra) raw locate units relocate V providers i D BufferedOrigin.ordinary (FixedPolicy.policy (extra:=extra) loader raw locate units relocate V providers root first i D (JointFamilies.ptr arms) evidence) Linker (Services i)).
Variable x : plan_item.
Variable l : lconfig.
Variable pc : nat.
Variable u : machine.
Hypothesis Passed : Joint.outside md x = true.
Hypothesis NoResume : resumes os md x = [].
Hypothesis Test : PacketChoice.route raw locate units relocate V providers library i x = true.
Hypothesis Object : exists n sig d args j pair, request x = Some (n,sig,d,args) /\ owner n = Some j /\
  SelectRuntime.fast_object (ImageViews.shared_world V) n = Some pair.
Hypothesis Site : site os md x l pc.
Hypothesis Cut : cuts os md pc = true.
Hypothesis Machine : reaches mode c pc u.
Let run state := run_by mode (OutsideStep:=effect) FileCall.owned (ReturnCut.result_by (Gimso.ir_runs (FixedPolicy.effect loader extra L)) w ge) ge lo
  (cuts os md) (rep os md state) c false l pc u.
Let tracked := tracking effect md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_by w md os a ge true mode)).

Theorem row_with : tracked c l pc u -> run tracked.
Proof.
  intro State. refine (row_by EntryPoint Ready os a mode Built Listing Policy x l pc u Passed NoResume Test Object Site Cut Machine State tracked _).
  intros here Local. apply FastCross.ordinary. eapply extend_run; [exact (proj2 (proj2 State))|].
  apply lift_run. exact (local_run _ _ _ _ _ Local).
Qed.

End Cut.
End Fixed.
End PrivateRoots.
(** The ordinary entry has no previous receipts. Its loaded arguments
    witness the start of both the linked replay and the paid path. *)
Lemma seed extra L w md os {rt} (a : addresses rt (output_lines os)) ge (mode : routing a) s enabled c pc :
  force_pieces (Regs.module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  SelectScope.all_on (family_with true enabled) md s = true -> program_ok md ge ->
  SelectRuntime.ready w md c -> s (call_function c) = true -> returns_outside a c /\ services mode w md c ->
  label_pc (output_lines os) (call_label c) = Some pc ->
  exists fr st x, let l := mkLConfig (placed fr st) [] (call_memory c) (-1) in
    call_frame (call_function c) (call_arguments c) = Some fr /\
    loaded (lo_place (layout_of md) (call_function c)) (fr_env fr) st /\ cuts os md pc = true /\
    site os md x l pc /\ ServiceCallerCuts.cut extra L w md os a ge mode [] c l pc (call_machine c).
Proof.
  intros Built Unique Checks Program Ready Selected Outside At.
  destruct (seed_entry w md os a ge true enabled Built Unique mode s c pc Checks Program Ready Selected Outside At)
    as (fr & st & x & Frame & Load & Cut & Site & _ & Inv).
  exists fr,st,x. split; [exact Frame|]. split; [exact Load|]. split; [exact Cut|]. split; [exact Site|].
  apply ServiceCallerCuts.enter; [split; [apply ExitHistory.begin|exact Inv]|].
  exists (-1), (mkConfig fr [] (call_memory c) (-1)), (mkLConfig (placed fr st) [] (call_memory c) (-1)).
  split; [lia|]. split; [exists fr,st; auto|apply rt_refl].
Qed.

(** Source locations preceding the call neither change the region
    table nor consume a receipt. The call itself consumes exactly one. *)
Lemma advance extra L md ge c l here next : program_ok md ge -> In (IFunc (call_function c)) md ->
  ServicePrefix.prefix extra L md ge c l -> SelectLiveness.local_path ge (layout_of md) [] l here ->
  ServicePrefix.edge extra L md ge here next -> ServicePrefix.prefix extra L md ge c next /\
  open_lstep (LinkedIR.E_link_roots extra L) ge (layout_of md) here next.
Proof.
  intros Program Member Before Local Edge. refine (ServicePrefix.advance_prefix extra L md ge c here next Program Member _ Edge).
  clear Edge.
  revert Before. induction Local as [x y (Step & _ & Same & _)|x|x y z _ A _ B]; auto.
  intro Before. refine (proj1 (ServicePrefix.advance_prefix extra L md ge c x y Program Member Before
    (conj (located_core _ _ _ _ _ Step) _))).
  intro Ok. split; [now apply persists_same|]. unfold OpenIR.regions_ok. now rewrite Same.
Qed.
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
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let effect := LinkedIR.E_link_roots extra L.
Variable Linker : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Hypothesis Gates : SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first.
Variable evidence : @SendCut.evidence count.
Hypothesis Exit : SendCut.ordinary (extra:=extra) raw V providers evidence.
Hypothesis Return : JointFamilies.DReturn (extra:=extra) raw locate units relocate V providers root first.
Hypothesis Pop : JointFamilies.Pop (extra:=extra) raw V providers.
Variable i : id.
Variable D : SelectRuntime.footprint.
Variable c : function_call.
Hypothesis DirectRow : JointFamilies.DirectRow (extra:=extra) raw locate units relocate V providers root first i D c BufferedOrigin.ordinary.
Let A := files i.
Let w := ImageViews.active_world V i D.
Let md := program A.
Let ge := env A.
Let sy := Abi.module_symbols md.
Let lo := layout_of md.
Section Cut.
Hypothesis EntryPoint : JointInvariant.entry (extra:=extra) raw locate units relocate V providers root first i D c BufferedOrigin.ordinary.
Hypothesis Ready : SelectRuntime.ready w md c.
Context (os : list (list (list line))) (a : addresses (rt A) (output_lines os)) (mode : routing a).
Hypothesis Built : force_pieces (Regs.module_code_allocated md) = Some os.
Hypothesis Listing : A = File md (output_lines os) (rt A) a ge (table A).
Hypothesis Policy : policy_of mode = policy_of (SendCut.mode (extra:=extra) raw V providers (JointFamilies.ptr arms)
  locate units relocate root first evidence Linker Services i D BufferedOrigin.ordinary).
Variable x : plan_item.
Variable l : lconfig.
Variable pc : nat.
Variable u : machine.
Hypothesis Passed : Joint.outside md x = true.
Hypothesis NoResume : resumes os md x = [].
Hypothesis Test : PacketChoice.route raw locate units relocate V providers library i x = true.
Hypothesis Object : exists n sig d args j pair, request x = Some (n,sig,d,args) /\ owner n = Some j /\
  SelectRuntime.fast_object (ImageViews.shared_world V) n = Some pair.
Hypothesis Site : site os md x l pc.
Hypothesis Cut : cuts os md pc = true.
Hypothesis Machine : reaches mode c pc u.
Let run state := run_by mode (OutsideStep:=effect) FileCall.owned (ReturnCut.result (extra:=extra) L w ge) ge lo
  (cuts os md) (rep os md state) c false l pc u.
(** The caller can now make another named call or present the paid
    path to the first service guard. Both use the same resumed cursor. *)
Theorem paid : let state := ServiceCallerCuts.cut extra L w md os a ge mode [] in state c l pc u -> run state.
Proof.
  intros state State. refine (row_by (extra:=extra) raw locate units relocate V providers library provide marks root first None evidence Linker Services Gates (SendCut.ordinary_return (extra:=extra) raw V providers evidence Exit) Return Pop i D c DirectRow EntryPoint Ready os a mode Built Listing Policy x l pc u Passed NoResume Test Object Site Cut Machine
    (ServiceCallerCuts.ordinary extra L w md os a ge mode [] c l pc u State) state _).
  destruct State as [[_ Before] Inv]. pose proof Inv as [_ _ _ _ _ _ _ _ Program].
  intros here Local next Edge. destruct (advance extra L md ge c l here next Program
    (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))) Before Local Edge) as [After Step].
  split; [exact Step|]. intros j v [Trace Resume]. exact (conj (conj Trace After) Resume).
Qed.
End Cut.
End Fixed.
End PrivateRoots.
