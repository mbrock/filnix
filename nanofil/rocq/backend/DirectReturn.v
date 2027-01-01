(** The caller must resume with the memory that the callee actually
    returned. We follow the result through the register moves and
    the release of the argument area, keeping the allocation history
    for that same execution. *)
From Stdlib Require Import String List ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance Single ExternalMachine.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64File Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation
  Gimso SelectRep SelectFile SelectFragment SelectStack SelectCall SelectDriver SelectInv SelectMoves SelectResult
  SelectRetained SelectProjection SelectInvoke OpenIR OpenLocated OpenReplay SelectImportRoots SelectImport
  SelectImportEntry SelectImportResume SelectImportResult SelectReservation SelectRelease SelectImportPacket SelectImportLane
  SelectImportExit SelectRouting SelectRoutes SelectImportSegment Amd64LoopGuard Amd64ProcedureLoop.
From Backend Require SelectRuntime SelectFramed SelectContext SelectFramedSafety SelectMapLocal SelectStubRoots SelectIndirectExit SelectStoreHeap.
From Backend Require Lift ExitHistory SelectLibraryLocals.
From Backend Require SelectTrack.
Import ListNotations.
Local Open Scope Z_scope.

Section PrivateRoots.
Context {extra : list Values.ptr}.
Definition back_at {allow_locals : bool} {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge c parent rc dest pop resume l site t m :=
  let lo := layout_of md in
  fragment result a c ge lo (fun dst here v => dst = None /\ here = l /\
    (balance w allow_locals c (lc_frame l) (lc_callers l) (lc_mem l) -> balance w allow_locals c (lc_frame l) (lc_callers l) m) /\
    exists st, let next := resume_at l site m st in
    open_lstep OutsideStep ge lo l next /\ open_reached LinkedIR.E_boundary md ge c next /\ open_replay LinkedIR.E_boundary md ge c next /\
    frame_ready next /\ fragment result a c ge lo (resumed w md os a c parent next)
      (rfast_result rc Registers (channels_of dest)) (resume + length (release pop))%nat next v)
    (release pop) resume l t.

Section Return.
Context {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (c : function_call).
Let base := call_machine c.
Let lo := layout_of md.

(** A call to a library routine restores the same frame as a call to
    compiled code. Both leave the same work for the caller before it
    can use the result. *)
Lemma returned_with_room (borrow : bool) l site b xs o m u parent before pl rc ls K ro arrays dest k pc v :
  let lf := lc_frame l in let f := lf_fn lf in let pm := lo_place lo f in
  let inner := SelectImport.invoke b xs (lc_mem l) u k in let child := call_machine inner in
  let links := frame_link rc parent :: ls in let F := import_context md c l site b k child links K ro arrays in
  let pop := import_pop (site_args site) in
  let D := SelectStubRoots.snapshot md (waiting_calls l site) links c inner (SelectRuntime.registered_frame w) (lent inner) K in
  program_ok md ge -> SelectRuntime.ready w md c -> open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  frame_ready l -> (borrow = false -> local_objects f = []) ->
  SelectLocalState.live w md c l before ->
  (local_objects f <> [] -> SelectLocalPrefix.declarations (site_rest site) <> [] -> forall low n, fst (SelectRuntime.local_space w) <= low ->
    SelectLocalSpace.room (low,snd (SelectRuntime.local_space w)) (lc_mem l) n -> SelectLocalSpace.room (low,snd (SelectRuntime.local_space w)) m n) ->
  (borrow = true -> SelectLibraryLocals.scoped (waiting_calls l site) (lc_mem l) m) ->
  (borrow = true -> balance w true c lf (lc_callers l) m) ->
  external_site ge (config_of lo l) site ->
  map_option (arg_x ge (view pm (lf_store lf))) (site_args site) = Some xs -> LinkedIR.accepted OutsideStep ge site xs (lc_mem l) o m ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> home_of pm rc dest -> site_result site = binding_of rc dest ->
  fn_ret (callee b) = Abi.result_ret (site_result site) -> packet_bytes inner = pop ->
  active_frame w md os a c parent l before -> backed c before ->
  suspended md base (lc_callers l) parent before ls rc child child ->
  stack child + 8 + pop = stack before -> 0 <= pop <= stack_slack - 16 ->
  chain md base (waiting_calls l site) child child links ->
  SelectLibraryLocals.prior_frames w md c l parent before ls K ro ->
  balance w borrow c lf (lc_callers l) (lc_mem l) ->
  retained_on w md c l child K ro arrays -> SelectRuntime.origin_links w rt ->
  (forall x, stack before <= x < stack base + 8 -> ~ lent inner x) ->
  SelectFramedSafety.valid_context w F inner ->
  SelectIndirectExit.returned_at F (SelectRuntime.rebind w D) inner k v site o m true ->
  back_at (allow_locals:=borrow) (result:=result) (OutsideStep:=OutsideStep) w md os a ge c parent rc dest pop pc l site v m.
Proof.
  intros lf f pm inner child links F pop D Program Ready Reach Replay Control Objects Live Done Keep Shift Site Args Safe Plan Ctx Framed Home Res
    Ret Amount State Map Saved SP Room Chain Frames Bank Prior Origins Away Context Returned.
  assert (Stacks : forall d e, object_region d (m_regions (lc_mem l)) = Some (mkRegion d e Stack Memory.Live) ->
    object_region d (m_regions m) = Some (mkRegion d e Stack Memory.Live)).
  { intros d e Found. pose proof (proj2 Safe (conj (proj1 Replay) (proj1 (proj2 Replay)))) as Boundary.
    apply (proj1 (LinkedIR.lifetimes site (lc_mem l) o m Boundary) d _ Found). left. discriminate. }
  assert (Active : local_objects f <> [] -> SelectLibraryLocals.scoped (waiting_calls l site) (lc_mem l) m).
  { intro Has. destruct borrow; [exact (Keep eq_refl)|contradiction (Has (Objects eq_refl))]. }
  assert (OldRows : SelectLibraryLocals.scoped (lc_callers l) (lc_mem l) m).
  { intros i n Row. destruct borrow; [|contradiction (no_saved _ (proj1 Bank) i Row)].
    apply (Keep eq_refl). destruct Row as (j & g & pd & x & sz & Pos & Dcl & At). exists (S j),g,pd,x,sz. auto. }
  destruct (SelectIndirectExit.restore_with_room w md os a c l site b xs o m parent before pl rc ls K ro arrays k child (symbol_name b) v true
    Ready Plan Ctx Framed State Map Saved ltac:(rewrite <- Amount in SP; exact SP) Chain Prior Away Frames
    (direct_at _ _ (proj1 (proj2 Site))) Live Active Done OldRows Context Returned Stacks)
    as (Current & Back & Old & K' & ro' & arrays' & Waiting & Trace & Restored & World & Scan & Free & Reserve & Words & Root).
  change (mkFunctionCall (symbol_name b) (callee b) xs (lc_mem l) child) with inner in Current,Words.
  rewrite Amount in Current.
  unfold back_at. rewrite <- (app_nil_r (release pop)). apply release_step; [exact Room|].
  intro h. split; [reflexivity|]. split; [reflexivity|]. split.
  { destruct borrow; [exact (fun _ => Shift eq_refl)|].
    intros [Empty Spare]. split; [exact Empty|]. rewrite (proj1 (proj2 Control) (Objects eq_refl)) in Spare.
    exact (SelectBank.resume _ _ _ _ (SelectBank.chain _ _ _ _ (SelectBank.refund w c [] _ _ Spare eq_refl) Reserve)). }
  set (t := released pop h v).
  assert (B : bytes t = bytes v) by apply released_bytes.
  assert (M : mapped t = mapped v) by apply released_map.
  assert (Change : private_change base v t) by (intros x _; now rewrite B,M).
  assert (Meta : SelectRuntime.metadata_kept w v t) by (intros x _; now rewrite B,M).
  specialize (Current h). fold t in Current.
  replace (refresh (lf_store (lc_frame l)) v) with (refresh (lf_store (lc_frame l)) t) in Current
    by (unfold t,released; destruct (pop >? 0); reflexivity).
  refine (resume_import w md os a ge c l site xs o m t child parent pl rc ls K' ro' arrays' dest k _ Program Ready Reach Replay
    Control _ (or_introl Site) Args Safe Plan Ctx Framed Home Res Current _ _ (SelectRest.waiting_bytes _ _ _ _ _ _ _ _ _ B Meta Waiting) _ _ Origins
    (SelectMapLocal.same_words _ _ _ _ _ _ B M Scan) ltac:(rewrite B; exact Free) _ _).
  - intro st. destruct (Restored st) as [L [Out Homes]]. split.
    + assert (BP : get_reg S64 RBP t = get_reg S64 RBP v) by (apply released_reg; discriminate).
      unfold SelectLocalState.live. cbn zeta. rewrite BP.
      unfold SelectLocalState.installed_at,SelectLocalState.uninstalled_at. rewrite B. exact L.
    + split; [exact Out|]. intros p r Lower Ctx' Fr x n d obj root InD At Test Slot j J.
      assert (BP : get_reg S64 RBP t = get_reg S64 RBP v) by (apply released_reg; discriminate).
      rewrite B,BP. eapply home_change; [exact (Homes p r Lower Ctx' Fr x n d obj root InD At Test Slot j J)|reflexivity|auto|auto|auto|exact Meta].
  - unfold backed. now rewrite M.
  - eapply chain_above; [exact Old|intros; now rewrite B].
  - intros x cap Slot. unfold SelectRuntime.word_at. rewrite B.
    eapply home_change; [exact (Trace x cap Slot)|reflexivity|auto|auto|auto|exact Meta].
  - destruct World as (cfg & Eq & Heap). exists cfg. split; [exact Eq|].
    exact (retained_change _ _ _ _ _ t _ _ _ Ready Heap M Change).
  - left. unfold FileCall.returned_words in Words. change (call_function inner) with (callee b) in Words.
    assert (Ty : fn_ret (callee b) = type_of rc dest) by (rewrite Ret,Res; destruct dest as [[[d|]|d]|p d|]; reflexivity).
    rewrite Ty in Words. unfold t,released. destruct (pop >? 0);
      destruct dest as [[[d|]|d]|[|] d|]; try contradiction; cbn [type_of result_type destination_type lane_class] in Words |- *;
      try destruct (temp_is_w rc d); destruct o as [[x|p|]| | | | | | | |]; try exact Words.
    all: destruct Words as (Clear & Addr & Low); split; [exact Clear|split; [exact Addr|]];
      eapply (SelectStoreHeap.lower_same _ m _ v); [reflexivity|reflexivity|intros; reflexivity|exact Low].
  - intros p Eq. subst o. unfold t. rewrite released_reg by discriminate.
    eapply home_change; [exact Root|reflexivity|auto|auto|auto|exact Meta].
Qed.

(** The caller may declare more objects after the call. In that case
    the returned memory must still have room for them. *)
Lemma delivered_with_room (borrow : bool) l site b xs o m u parent before pl rc ls K ro arrays dest k pc v :
  let lf := lc_frame l in let f := lf_fn lf in let pm := lo_place lo f in
  let inner := SelectImport.invoke b xs (lc_mem l) u k in let child := call_machine inner in
  let links := frame_link rc parent :: ls in let F := import_context md c l site b k child links K ro arrays in
  let pop := import_pop (site_args site) in
  let D := SelectStubRoots.snapshot md (waiting_calls l site) links c inner (SelectRuntime.registered_frame w) (lent inner) K in
  program_ok md ge -> SelectRuntime.ready w md c -> open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  frame_ready l -> (borrow = false -> local_objects f = []) ->
  SelectLocalState.live w md c l before ->
  (local_objects f <> [] -> SelectLocalPrefix.declarations (site_rest site) <> [] -> forall low n, fst (SelectRuntime.local_space w) <= low ->
    SelectLocalSpace.room (low,snd (SelectRuntime.local_space w)) (lc_mem l) n -> SelectLocalSpace.room (low,snd (SelectRuntime.local_space w)) m n) ->
  (borrow = true -> SelectLibraryLocals.scoped (waiting_calls l site) (lc_mem l) m) ->
  (borrow = true -> balance w true c lf (lc_callers l) m) ->
  external_site ge (config_of lo l) site ->
  map_option (arg_x ge (view pm (lf_store lf))) (site_args site) = Some xs -> LinkedIR.accepted OutsideStep ge site xs (lc_mem l) o m ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> home_of pm rc dest -> site_result site = binding_of rc dest ->
  fn_ret (callee b) = Abi.result_ret (site_result site) -> packet_bytes inner = pop ->
  active_frame w md os a c parent l before -> backed c before ->
  suspended md base (lc_callers l) parent before ls rc child child ->
  stack child + 8 + pop = stack before -> 0 <= pop <= stack_slack - 16 ->
  chain md base (waiting_calls l site) child child links ->
  SelectLibraryLocals.prior_frames w md c l parent before ls K ro ->
  balance w borrow c lf (lc_callers l) (lc_mem l) ->
  retained_on w md c l child K ro arrays -> SelectRuntime.origin_links w rt ->
  (forall x, stack before <= x < stack base + 8 -> ~ lent inner x) ->
  SelectFramedSafety.valid_context w F inner ->
  SelectFramedSafety.delivered_open_with OutsideStep F (SelectRuntime.rebind w D) (environment b) inner k v o m ->
  back_at (allow_locals:=borrow) (result:=result) (OutsideStep:=OutsideStep) w md os a ge c parent rc dest pop pc l site v m.
Proof.
  intros lf f pm inner child links F pop D Program Ready Reach Replay Control Objects Live Done Keep Shift Site Args Safe Plan Ctx Framed Home Res
    Ret Amount State Map Saved SP Room Chain Frames Bank Prior Origins Away Context Delivery.
  assert (Returned : SelectIndirectExit.returned_at F (SelectRuntime.rebind w D) inner k v site o m true).
  { destruct Delivery as (fr & fuel & ir & K' & ro' & arrays' & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rest).
    now exists K',ro',arrays'. }
  exact (returned_with_room borrow l site b xs o m u parent before pl rc ls K ro arrays dest k pc v
    Program Ready Reach Replay Control Objects Live Done Keep Shift Site Args Safe Plan Ctx Framed Home Res
    Ret Amount State Map Saved SP Room Chain Frames Bank Prior Origins Away Context Returned).
Qed.

(** A caller with no declarations left needs no further space. *)
Lemma delivered (borrow : bool) l site b xs o m u parent before pl rc ls K ro arrays dest k pc v :
  let lf := lc_frame l in let f := lf_fn lf in let pm := lo_place lo f in
  let inner := SelectImport.invoke b xs (lc_mem l) u k in let child := call_machine inner in
  let links := frame_link rc parent :: ls in let F := import_context md c l site b k child links K ro arrays in
  let pop := import_pop (site_args site) in
  let D := SelectStubRoots.snapshot md (waiting_calls l site) links c inner (SelectRuntime.registered_frame w) (lent inner) K in
  program_ok md ge -> SelectRuntime.ready w md c -> open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  frame_ready l -> (borrow = false -> local_objects f = []) ->
  SelectLocalState.live w md c l before ->
  (local_objects f <> [] -> SelectLocalPrefix.declarations (site_rest site) = []) ->
  (borrow = true -> SelectLibraryLocals.scoped (waiting_calls l site) (lc_mem l) m) ->
  (borrow = true -> balance w true c lf (lc_callers l) m) ->
  external_site ge (config_of lo l) site ->
  map_option (arg_x ge (view pm (lf_store lf))) (site_args site) = Some xs -> LinkedIR.accepted OutsideStep ge site xs (lc_mem l) o m ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> home_of pm rc dest -> site_result site = binding_of rc dest ->
  fn_ret (callee b) = Abi.result_ret (site_result site) -> packet_bytes inner = pop ->
  active_frame w md os a c parent l before -> backed c before ->
  suspended md base (lc_callers l) parent before ls rc child child ->
  stack child + 8 + pop = stack before -> 0 <= pop <= stack_slack - 16 ->
  chain md base (waiting_calls l site) child child links ->
  SelectLibraryLocals.prior_frames w md c l parent before ls K ro ->
  balance w borrow c lf (lc_callers l) (lc_mem l) ->
  retained_on w md c l child K ro arrays -> SelectRuntime.origin_links w rt ->
  (forall x, stack before <= x < stack base + 8 -> ~ lent inner x) ->
  SelectFramedSafety.valid_context w F inner ->
  SelectFramedSafety.delivered_open_with OutsideStep F (SelectRuntime.rebind w D) (environment b) inner k v o m ->
  back_at (allow_locals:=borrow) (result:=result) (OutsideStep:=OutsideStep) w md os a ge c parent rc dest pop pc l site v m.
Proof.
  intros lf f pm inner child links F pop D Program Ready Reach Replay Control Objects Live Done.
  exact (delivered_with_room borrow l site b xs o m u parent before pl rc ls K ro arrays dest k pc v
    Program Ready Reach Replay Control Objects Live (fun H Pending => False_rect _ (Pending (Done H)))).
Qed.
Local Open Scope nat_scope.
Let cut := cuts os md.
Context (L : LinkedIR.links) (borrow : bool).
Let recorded mode := Lift.recorded (extra:=extra) w L (inv_by w md os a ge borrow mode).

(** If the packet fits in registers, the call itself takes the IR step.
    Otherwise the stack adjustment takes that step before the first move. *)
Lemma resume_by mode parent rc dest pop resume l call r initial start u m F post :
  let routed := rep os md post in
  let moves := rfast_result rc Registers (channels_of dest) in
  let last := resume + length (release pop ++ moves) in
  inv_by w md os a ge borrow mode c initial start u -> balance w borrow c (lc_frame l) (lc_callers l) (lc_mem l) ->
  ExitHistory.trace w (LinkedIR.E_link_roots extra L) (call_memory c) m -> straight md os resume (release pop ++ moves) ->
  ordinary_cut os md last -> (forall m st, exists y, site os md y (resume_at l call m st) last) ->
  back_at (allow_locals:=borrow) (OutsideStep:=F) (result:=result) w md os a ge c parent rc dest pop resume l call r m ->
  (forall st, let next := resume_at l call m st in open_lstep F ge lo l next ->
    open_lstep OutsideStep ge lo l next /\ (forall v, recorded mode c next last v -> post c next last v)) ->
  advance_by (OutsideStep:=OutsideStep) a c ge lo cut routed result mode l resume r.
Proof.
  intros routed moves last [Ready Outside Origin _ _ _ _ _ Program] Reserve History [Tail Quiet] [Cut Start] Site Back Keep.
  destruct (placed_split _ _ _ _ Tail) as [Pop Moves].
  rewrite length_app in Quiet. unfold last in Cut,Start,Site. rewrite length_app in Cut,Start,Site.
  pose proof (result_stays mode rc pop dest) as Here. fold moves in Here.
  pose proof (before_result_by (OutsideStep:=OutsideStep) a c ge lo cut routed result mode (release pop) resume l r _
    ltac:(intros line H; apply Here; apply in_or_app; now left)
    ltac:(unfold release; destruct (pop >? 0)%Z; repeat constructor) Pop ltac:(intros; apply Quiet; lia) Back) as Release.
  assert (Done : match release pop with [] => advance_by (OutsideStep:=OutsideStep) a c ge lo cut routed result mode l resume r
    | _ => run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut routed c (cut resume) l resume r end).
  { apply Release. intros dst here t j (-> & -> & Kept & st & Step & Reach & Replay & Frame & Read) At.
    change (j = resume + length (release pop)) in At. subst j. set (next := resume_at l call m st) in *.
    destruct (Keep st Step) as [Actual Record]. unfold last in Record. rewrite length_app in Record.
    exists next. split; [now apply rt_step|].
    assert (Pos : 0 < length moves) by (unfold moves; destruct dest as [[[d|]|d]|p d|x y]; cbn; lia).
    rewrite Quiet by lia. fold moves in Read.
    destruct moves as [|line tail]; [inversion Pos|].
    refine (segment_local (OutsideStep:=OutsideStep) mode c ge lo cut routed _ (resume + (length (release pop) + length (line::tail))) next
      _ (line::tail) _ next t ltac:(intros x H; apply Here; apply in_or_app; now right) (rt_refl _ _ _) Moves ltac:(lia) ltac:(intros; apply Quiet; lia) Read).
    intros dst mid t' j _ (-> & -> & Backed & State & Roots & Live) To. cbn [SelectFragment.destination] in To. subst j.
    split; [exact Cut|]. split; [apply Site|]. apply Record. split; [exact History|]. constructor; try assumption. apply running; eauto.
    exact (Kept Reserve). }
  destruct (release pop); [exact Done|exists l; split; [apply rt_refl|exact Done]].
Qed.

Lemma resume mode parent rc dest pop resume l call r initial start u m :
  let moves := rfast_result rc Registers (channels_of dest) in
  let last := resume + length (release pop ++ moves) in
  inv_by w md os a ge borrow mode c initial start u -> balance w borrow c (lc_frame l) (lc_callers l) (lc_mem l) ->
  ExitHistory.trace w (LinkedIR.E_link_roots extra L) (call_memory c) m -> straight md os resume (release pop ++ moves) ->
  ordinary_cut os md last -> (forall m st, exists y, site os md y (resume_at l call m st) last) ->
  back_at (allow_locals:=borrow) (OutsideStep:=OutsideStep) (result:=result) w md os a ge c parent rc dest pop resume l call r m ->
  advance_by (OutsideStep:=OutsideStep) a c ge lo cut (rep os md (recorded mode)) result mode l resume r.
Proof.
  intros moves last Inv Bank Trace Tail Done Site Back.
  exact (resume_by mode parent rc dest pop resume l call r initial start u m OutsideStep (recorded mode)
    Inv Bank Trace Tail Done Site Back (fun _ Step => conj Step (fun _ H => H))).
Qed.
End Return.
End PrivateRoots.
