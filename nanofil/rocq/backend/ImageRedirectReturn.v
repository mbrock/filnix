(** A call to a strong definition returns straight to the caller. The
    caller recovers its [[root]] words from the registration it made
    before the call, then releases the argument slots and reads the result. *)
From Stdlib Require Import String List ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance Single ExternalMachine.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64File Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation
  Gimso SelectRep SelectFile SelectFragment SelectStack SelectCall SelectDriver SelectInv SelectMoves SelectResult
  SelectRetained SelectProjection SelectInvoke OpenIR OpenLocated OpenReplay SelectImportRoots SelectImport
  SelectImportEntry SelectImportResume SelectImportResult SelectReservation SelectRelease SelectImportPacket SelectImportLane
  SelectImportExit SelectRouting SelectRoutes SelectImportSegment Amd64LoopGuard Amd64ProcedureLoop.
From Backend Require SelectRuntime SelectFramed SelectContext SelectFramedSafety SelectMapLocal SelectStubRoots SelectIndirectExit SelectStoreHeap.
Import ListNotations.
Local Open Scope Z_scope.

Section Return.
Context {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (c : function_call).
Let base := call_machine c.
Let lo := layout_of md.

Lemma delivered l site b xs o m u parent before pl rc ls K ro arrays dest k pc v :
  let lf := lc_frame l in let f := lf_fn lf in let pm := lo_place lo f in
  let inner := SelectImport.invoke b xs (lc_mem l) u k in let child := call_machine inner in
  let links := frame_link rc parent :: ls in let F := import_context md c l site b k child links K ro arrays in
  let pop := import_pop (site_args site) in
  let D := SelectStubRoots.snapshot md (waiting_calls l site) links c inner (SelectRuntime.registered_frame w) (lent inner) K in
  program_ok md ge -> SelectRuntime.ready w md c -> open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  frame_ready l -> local_objects f = [] -> external_site ge (config_of lo l) site ->
  map_option (arg_x ge (view pm (lf_store lf))) (site_args site) = Some xs -> LinkedIR.accepted OutsideStep ge site xs (lc_mem l) o m ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> home_of pm rc dest -> site_result site = binding_of rc dest ->
  fn_ret (callee b) = Abi.result_ret (site_result site) -> packet_bytes inner = pop ->
  active_frame w md os a c parent l before -> backed c before ->
  suspended md base (lc_callers l) parent before ls rc child child ->
  stack child + 8 + pop = stack before -> 0 <= pop <= stack_slack - 16 ->
  chain md base (waiting_calls l site) child child links ->
  SelectLibraryLocals.prior_frames w md c l parent before ls K ro ->
  balance w false c lf (lc_callers l) (lc_mem l) ->
  retained_on w md c l child K ro arrays -> SelectRuntime.origin_links w rt ->
  (forall x, stack before <= x < stack base + 8 -> ~ lent inner x) ->
  SelectFramedSafety.valid_context w F inner ->
  SelectFramedSafety.delivered_open_with OutsideStep F (SelectRuntime.rebind w D) (environment b) inner k v o m ->
  back_at (allow_locals:=false) (result:=result) (OutsideStep:=OutsideStep) w md os a ge c parent rc dest pop pc l site v.
Proof.
  intros lf f pm inner child links F pop D Program Ready Reach Replay Control Objects Site Args Safe Plan Ctx Framed Home Res
    Ret Amount State Map Saved SP Room Chain Frames [Empty _] Prior Origins Away Context Delivery.
  assert (Returned : SelectIndirectExit.returned_at F (SelectRuntime.rebind w D) inner k v site o m true).
  { destruct Delivery as (fr & fuel & ir & K' & ro' & arrays' & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rest).
    now exists K',ro',arrays'. }
  assert (Stacks : forall d e, object_region d (m_regions (lc_mem l)) = Some (mkRegion d e Stack Memory.Live) ->
    object_region d (m_regions m) = Some (mkRegion d e Stack Memory.Live)).
  { intros d e Found. pose proof (proj2 Safe (conj (proj1 Replay) (proj1 (proj2 Replay)))) as Boundary.
    apply (proj1 (LinkedIR.lifetimes site (lc_mem l) o m Boundary) d _ Found). left. discriminate. }
  destruct (SelectIndirectExit.restore w md os a c l site b xs o m parent before pl rc ls K ro arrays k child (symbol_name b) v true
    Ready Plan Ctx Framed State Map Saved ltac:(rewrite <- Amount in SP; exact SP) Chain Prior Away Frames
    (direct_at _ _ (proj1 (proj2 Site))) (fun Has => False_rect _ (Has Objects))
    (fun Has => False_rect _ (Has Objects))
    (fun i Row => False_rect _ (no_saved _ Empty i Row)) Context Returned Stacks)
    as (Current & Back & Old & K' & ro' & arrays' & Waiting & Trace & _ & World & Scan & Free & Reserve & Words & Root).
  change (mkFunctionCall (symbol_name b) (callee b) xs (lc_mem l) child) with inner in Current,Words.
  rewrite Amount in Current.
  unfold back_at. rewrite <- (app_nil_r (release pop)). apply release_step; [exact Room|].
  intro h. split; [reflexivity|]. split; [reflexivity|]. exists m. split.
  { intros [_ Spare]. split; [exact Empty|]. rewrite (proj1 (proj2 Control) Objects) in Spare.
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
  - intro st. split; [intro Has; exact (False_rect _ (Has Objects))|now apply empty_locals].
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
Local Open Scope nat_scope.
Let cut := cuts os md.
Let routed mode := rep os md (inv_by w md os a ge false mode).

(** If the packet fits in registers, the call itself takes the IR step.
    Otherwise the stack adjustment takes that step before the first move. *)
Lemma resume mode parent rc dest pop resume l call r initial start u :
  let moves := rfast_result rc Registers (channels_of dest) in
  let last := resume + length (release pop ++ moves) in
  inv_by w md os a ge false mode c initial start u -> balance w false c (lc_frame l) (lc_callers l) (lc_mem l) ->
  local_objects (lf_fn (lc_frame l)) = [] -> straight md os resume (release pop ++ moves) ->
  ordinary_cut os md last -> (forall m st, exists y, site os md y (resume_at l call m st) last) ->
  back_at (allow_locals:=false) (OutsideStep:=OutsideStep) (result:=result) w md os a ge c parent rc dest pop resume l call r ->
  advance_by (OutsideStep:=OutsideStep) a c ge lo cut (routed mode) result mode l resume r.
Proof.
  intros moves last [Ready Outside Origin _ _ _ _ _ Program] Reserve Objects [Tail Quiet] [Cut Start] Site Back.
  destruct (placed_split _ _ _ _ Tail) as [Pop Moves].
  rewrite length_app in Quiet. unfold last in Cut,Start,Site. rewrite length_app in Cut,Start,Site.
  pose proof (result_stays mode rc pop dest) as Here. fold moves in Here.
  pose proof (before_result_by (OutsideStep:=OutsideStep) a c ge lo cut (routed mode) result mode (release pop) resume l r _
    ltac:(intros line H; apply Here; apply in_or_app; now left)
    ltac:(unfold release; destruct (pop >? 0)%Z; repeat constructor) Pop ltac:(intros; apply Quiet; lia) Back) as Release.
  assert (Done : match release pop with [] => advance_by (OutsideStep:=OutsideStep) a c ge lo cut (routed mode) result mode l resume r
    | _ => run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut (routed mode) c (cut resume) l resume r end).
  { apply Release. intros dst here t j (-> & -> & m & Kept & st & Step & Reach & Replay & Frame & Read) At.
    change (j = resume + length (release pop)) in At. subst j. set (next := resume_at l call m st) in *.
    exists next. split; [now apply rt_step|].
    assert (Pos : 0 < length moves) by (unfold moves; destruct dest as [[[d|]|d]|p d|x y]; cbn; lia).
    rewrite Quiet by lia. fold moves in Read.
    destruct moves as [|line tail]; [inversion Pos|].
    refine (segment_local mode c ge lo cut (routed mode) _ (resume + (length (release pop) + length (line::tail))) next
      _ (line::tail) _ next t ltac:(intros x H; apply Here; apply in_or_app; now right) (rt_refl _ _ _) Moves ltac:(lia) ltac:(intros; apply Quiet; lia) Read).
    intros dst mid t' j _ (-> & -> & Backed & State & Roots & Live) To. cbn [SelectFragment.destination] in To. subst j.
    split; [exact Cut|]. split; [apply Site|]. constructor; try assumption. apply running; eauto.
    exact (Kept Reserve). }
  destruct (release pop); [exact Done|exists l; split; [apply rt_refl|exact Done]].
Qed.
End Return.
