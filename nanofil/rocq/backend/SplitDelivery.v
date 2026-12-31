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
From Backend Require RootMoves RootSaved RootRestore RootKind RootCarry ColdOrigin PacketRoot ImageOrigin ProviderRoot.

From Backend Require SplitMoves SplitRestore.
Definition adapter_back_at {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge c root parent rc dest pop resume l site t m child :=
  let lo := layout_of md in
  fragment result a root ge lo (fun dst here v => dst = None /\ here = l /\
    balance w true c (lc_frame l) (lc_callers l) m /\
    exists st, let next := resume_at l site m st in
    open_lstep OutsideStep ge lo l next /\ open_reached LinkedIR.E_boundary md ge c next /\ open_replay LinkedIR.E_boundary md ge c next /\
    frame_ready next /\ fragment result a root ge lo (fun dst last z => RootMoves.resumed w md os a c root v parent next dst last z /\ (forall x, RootSaved.window c root x -> bytes z x = bytes child x))
      (rfast_result rc Registers (channels_of dest)) (resume + length (release pop))%nat next v)
    (release pop) resume l t.

Section Return.
Context {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (c root : function_call).
Let base := call_machine c.
Let lo := layout_of md.

Lemma returned l site b xs o m u parent before pl rc ls K ro arrays k pc v dest :
  let lf := lc_frame l in let f := lf_fn lf in let pm := lo_place lo f in
  let inner := SelectImport.invoke b xs (lc_mem l) u k in let child := call_machine inner in
  let links := frame_link rc parent :: ls in let F := SelectContext.Context base (ImageOrigin.lent c) k links (local_projection md (waiting_calls l site) links (lc_mem l) base child) K ro arrays (SelectRep.args_of (callee b)) in
  let pop := import_pop (site_args site) in
  let D := SelectStubRoots.snapshot md (waiting_calls l site) links c inner (SelectRuntime.registered_frame w) (lent inner) K in
  program_ok md ge -> RootSaved.setup w md c root -> callers_linked w (call_machine root) child child -> open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  frame_ready l -> SelectLocalState.live w md c l before ->
  SelectLibraryLocals.scoped (waiting_calls l site) (lc_mem l) m ->
  (local_objects f <> [] -> SelectLocalPrefix.declarations (site_rest site) <> [] -> forall low n, fst (SelectRuntime.local_space w) <= low ->
    SelectLocalSpace.room (low,snd (SelectRuntime.local_space w)) (lc_mem l) n -> SelectLocalSpace.room (low,snd (SelectRuntime.local_space w)) m n) ->
  external_site ge (config_of lo l) site ->
  map_option (arg_x ge (view pm (lf_store lf))) (site_args site) = Some xs -> LinkedIR.accepted OutsideStep ge site xs (lc_mem l) o m ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> home_of pm rc dest -> site_result site = binding_of rc dest ->
  fn_ret (callee b) = Abi.result_ret (site_result site) -> packet_bytes inner = pop ->
  active_frame w md os a root parent l before -> PacketRoot.backed c before ->
  suspended md (call_machine root) (lc_callers l) parent before ls rc child child ->
  stack child + 8 + pop = stack before -> 0 <= pop <= stack_slack - 16 ->
  chain md (call_machine root) (waiting_calls l site) child child links ->
  (chain md (call_machine root) (lc_callers l) parent before ls /\ waiting_all w md K (lc_mem l) ro before (lc_callers l) ls /\ SelectRuntime.metadata_kept w base before) ->
  balance w true c lf (lc_callers l) m ->
  retained_on w md c l child K ro arrays -> SelectRuntime.origin_links w rt ->
  (forall x, stack before <= x < stack base + 8 -> ~ lent inner x) ->
  SelectFramedSafety.valid_context w F inner ->
  SelectIndirectExit.returned_at F (SelectRuntime.rebind w D) inner k v site o m true ->
  adapter_back_at (result:=result) (OutsideStep:=OutsideStep) w md os a ge c root parent rc dest pop pc l site v m child.
Proof.
  intros lf f pm inner child links F pop D Program Ready Links Reach Replay Control Live Keep Done Site Args Safe Plan Ctx Framed Home Res
    Ret Amount State Map Saved SP Room Chain Frames Bank Prior Origins Away Context Returned.
  assert (Stacks : forall d e, object_region d (m_regions (lc_mem l)) = Some (mkRegion d e Stack Memory.Live) ->
    object_region d (m_regions m) = Some (mkRegion d e Stack Memory.Live)).
  { intros d e Found. pose proof (proj2 Safe (conj (proj1 Replay) (proj1 (proj2 Replay)))) as Boundary.
    apply (proj1 (LinkedIR.lifetimes site (lc_mem l) o m Boundary) d _ Found). left. discriminate. }
  assert (OldRows : SelectLibraryLocals.scoped (lc_callers l) (lc_mem l) m).
  { intros i n Row. apply Keep. destruct Row as (j & g & pd & x & sz & Pos & Dcl & At). exists (S j),g,pd,x,sz. auto. }
  destruct (SplitRestore.restore_scoped w md os a c root l site b xs o m parent before pl rc ls K ro arrays k child (symbol_name b) v true
    Ready Links Plan Ctx Framed State Map Saved ltac:(rewrite <- Amount in SP; exact SP) Chain Prior Away Frames
    (direct_at _ _ (proj1 (proj2 Site))) Live (fun _ => Keep) Done OldRows Context Returned Stacks)
    as (WindowEq & Current & Back & Old & K' & ro' & arrays' & Waiting & Trace & Restored & World & Scan & Free & Reserve & Words & Root).
  change (mkFunctionCall (symbol_name b) (callee b) xs (lc_mem l) child) with inner in Current,Words.
  rewrite Amount in Current.
  unfold adapter_back_at. rewrite <- (app_nil_r (release pop)). apply release_step; [exact Room|].
  intro h. split; [reflexivity|]. split; [reflexivity|]. split.
  { exact Bank. }
  set (t := released pop h v).
  assert (B : bytes t = bytes v) by apply released_bytes.
  assert (M : mapped t = mapped v) by apply released_map.
  assert (Change : private_change base v t) by (intros x _; now rewrite B,M).
  assert (Meta : SelectRuntime.metadata_kept w v t) by (intros x _; now rewrite B,M).
  specialize (Current h). fold t in Current.
  replace (refresh (lf_store (lc_frame l)) v) with (refresh (lf_store (lc_frame l)) t) in Current
    by (unfold t,released; destruct (pop >? 0); reflexivity).
  pose proof (SplitMoves.resume_import (result:=result) (OutsideStep:=OutsideStep) w md os a ge c root l site xs o m t child parent pl rc ls K' ro' arrays' dest k (pc+length (release pop))%nat) as Read.
  enough (Out : exists st, let next := resume_at l site m st in open_lstep OutsideStep ge lo l next /\ open_reached LinkedIR.E_boundary md ge c next /\ open_replay LinkedIR.E_boundary md ge c next /\ frame_ready next /\ fragment result a root ge lo (RootMoves.resumed w md os a c root t parent next) (rfast_result rc Registers (channels_of dest)) (pc+length (release pop))%nat next t).
  { destruct Out as (st & Step & Path & Replay2 & Control2 & Run). exists st. refine (conj Step (conj Path (conj Replay2 (conj Control2 _)))).
    rewrite app_nil_r. eapply conclude; [exact Run|]. intros dst last z Post. split; [exact Post|]. intros x X. rewrite (proj1 (proj2 (proj2 Post)) x X),B. now apply WindowEq. }
  refine (Read Program Ready Reach Replay
    Control _ (or_introl Site) Args Safe Plan Ctx Framed Home Res Current _ _ (SelectRest.waiting_bytes _ _ _ _ _ _ _ _ _ B Meta Waiting) _ _ Origins
    (SelectMapLocal.same_words _ _ _ _ _ _ B M Scan) ltac:(rewrite B; exact Free) _ _).
  - intro st. destruct (Restored st) as [L [Out Homes]]. split.
    + assert (BP : get_reg S64 RBP t = get_reg S64 RBP v) by (apply released_reg; discriminate).
      unfold SelectLocalState.live. cbn zeta. rewrite BP.
      unfold SelectLocalState.installed_at,SelectLocalState.uninstalled_at. rewrite B. exact L.
    + split; [exact Out|]. intros p r Lower Ctx' Fr x n d obj slotroot InD At Test Slot j J.
      assert (BP : get_reg S64 RBP t = get_reg S64 RBP v) by (apply released_reg; discriminate).
      rewrite B,BP. eapply home_change; [exact (Homes p r Lower Ctx' Fr x n d obj slotroot InD At Test Slot j J)|reflexivity|auto|auto|auto|exact Meta].
  - unfold PacketRoot.backed. now rewrite M.
  - eapply chain_above; [exact Old|intros; now rewrite B].
  - intros x cap Slot. unfold SelectRuntime.word_at. rewrite B.
    eapply home_change; [exact (Trace x cap Slot)|reflexivity|auto|auto|auto|exact Meta].
  - destruct World as (cfg & Eq & Heap). exists cfg. split; [exact Eq|].
    exact (retained_change_by _ _ _ _ _ t _ _ _ (ColdOrigin.source_preservation w md c (proj2 (ColdOrigin.source_entry _ _ _) (or_intror (RootSaved.ready _ _ _ _ Ready)))) Heap M Change).
  - left. unfold FileCall.returned_words in Words. change (call_function inner) with (callee b) in Words.
    assert (Ty : fn_ret (callee b) = type_of rc dest) by (rewrite Ret,Res; destruct dest as [[[d|]|d]|p d|];reflexivity).
    rewrite Ty in Words. unfold t,released. destruct (pop >? 0);
      destruct dest as [[[d|]|d]|[|] d|]; try contradiction; cbn [type_of result_type destination_type lane_class] in Words |- *;
      try destruct (temp_is_w rc d); destruct o as [[x|p|]| | | | | | | |]; try exact Words.
    all: destruct Words as (Clear & Addr & Low); split; [exact Clear|split; [exact Addr|]];
      eapply (SelectStoreHeap.lower_same _ m _ v); [reflexivity|reflexivity|intros; reflexivity|exact Low].
  - intros p Eq. subst o. unfold t. rewrite released_reg by discriminate.
    eapply home_change; [exact Root|reflexivity|auto|auto|auto|exact Meta].
Qed.
End Return.

(** A caller reclaims its stack arguments before reading a result.
    We attach the IR call to the last instruction before that read.
    This is the stack adjustment if there is one, or the thunk's
    return if all the arguments fit in registers. *)

From Stdlib Require Import String List Arith Relations Lia ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Machine Amd64Memory Amd64Word Amd64Flow Amd64Procedure
  Amd64ProcedureLoop Amd64LoopGuard Amd64AuditCompiler Located LocatedAllocation Gimso SelectRep SelectLayout
  Amd64File SelectFile SelectFragment SelectDriver SelectInv SelectRoutes SelectResult SelectReservation
  OpenIR OpenLocated SelectImport SelectThunkExit SelectImportExit SelectImportResume SelectImportResult SelectOutsideCall SelectImportLane.
From Backend Require Import SelectRouting.
From Backend Require SelectRuntime SelectRetained SelectRun.
From Backend Require SelectImportSegment BufferEntry RootSegment RootSaved RootKind RootCut ProviderRoot RootCarry ImageOrigin PacketRoot RootMoves Ledger History.
Import ListNotations.
Local Open Scope nat_scope.

From Backend Require Import SelectStack SelectRelease SelectCall SelectReturn SelectMoves SelectResult.
From Backend Require RootDelivery.
Section Finish.
Context {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} (Local : local_exit result).
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (c root : function_call).
Let lo := layout_of md.
Let cut := cuts os md.
Lemma resume mode parent rc pop resume l call r initial start u m child dest :
  let moves := rfast_result rc Registers (channels_of dest) in
  let last := resume + length (release pop ++ moves) in
  let rel := rep os md (RootDelivery.indexed_with w md os a ge root true OutsideStep mode) in
  PacketRoot.adapter c = true -> RootCut.current w md os a ge true (RootKind.support w md os a mode) [] c root initial start u ->
  open_reached OutsideStep md ge c l -> Ledger.account w (call_memory c) (lc_mem l) -> History.paid w (lc_mem l) m ->
  (forall x, RootSaved.window c root x -> bytes child x = bytes u x) ->
  SelectImportSegment.straight md os resume (release pop ++ moves) -> ordinary_cut os md last ->
  (forall m st, exists y, site os md y (resume_at l call m st) last) ->
  adapter_back_at (OutsideStep:=OutsideStep) (result:=result) w md os a ge c root parent rc dest pop resume l call r m child ->
  RootDelivery.advance_by (OutsideStep:=OutsideStep) a c ge lo cut rel result mode l resume r.
Proof.
  intros moves last rel Adapter [Facts Outside Origin Program _ _ _ Base _ _ _ _ Reserve] Actual Account Paid Sent [Tail Quiet] [Cut Start] Site Back.
  pose proof (RootCarry.setup _ _ _ _ _ _ Adapter _ Facts Base) as Setup.
  destruct (RootCarry.lookup _ _ _ _ _ _ Adapter _ Base) as (apc & Addr & Lookup).
  assert (Word : line_at a (caller_pc (call_machine root)) = Some apc) by now rewrite Addr.
  pose proof (RootSaved.root _ _ _ _ Setup) as Root.
  destruct (placed_split _ _ _ _ Tail) as [Pop Moves].
  rewrite length_app in Quiet. unfold last in Cut,Start,Site. rewrite length_app in Cut,Start,Site.
  pose proof (result_stays mode rc pop dest) as Here. fold moves in Here.
  pose proof (RootDelivery.before_result_by (OutsideStep:=OutsideStep) a c ge lo cut rel result mode (release pop) resume l r _
    ltac:(intros line H; apply Here; apply in_or_app; now left)
    ltac:(unfold release; destruct (pop >? 0)%Z; repeat constructor) Pop ltac:(intros; apply Quiet; lia)
    (RootSegment.adapter_fragment Local c root a ge lo _ _ _ _ _ apc Root Word Back)) as Release.
  assert (Done : match release pop with [] => RootDelivery.advance_by (OutsideStep:=OutsideStep) a c ge lo cut rel result mode l resume r
    | _ => run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo cut rel c (cut resume) l resume r end).
  { apply Release. intros dst here t j (-> & -> & Kept & st & Step & Reach & Replay & Frame & Read) At.
    change (j = resume + length (release pop)) in At. subst j. set (next := resume_at l call m st) in *.
    exists next. split; [now apply rt_step|].
    assert (Pos : 0 < length moves) by (unfold moves; destruct dest as [[[d|]|d]|p d|x y]; cbn; lia).
    rewrite Quiet by lia. fold moves in Read. clearbody moves.
    destruct moves as [|line tail]; [inversion Pos|].
    refine (RootSegment.segment_local mode c ge lo cut rel _ (resume + (length (release pop) + length (line::tail))) next
      _ (line::tail) _ next t ltac:(intros x H; apply Here; apply in_or_app; now right) (rt_refl _ _ _) Moves ltac:(lia) ltac:(intros; apply Quiet; lia)
      (RootSegment.adapter_fragment Local c root a ge lo _ _ _ _ _ apc Root Word Read)).
    intros dst mid z j _ [(-> & -> & B & Map & State & Roots & Live) Same] To.
    cbn [SelectFragment.destination] in To. subst j. split; [exact Cut|]. split; [apply Site|]. split.
    2: { split; [|exact (Ledger.advance _ _ _ _ Account Paid)].
      destruct Actual as (z0 & ini & first & Neg & Begin & Path). exists z0,ini,first. split; [exact Neg|].
      split; [exact Begin|eapply rt_trans; [exact Path|now apply rt_step]]. }
    constructor; try assumption.
    - unfold ImageOrigin.backed,ImageOrigin.lent. now rewrite Adapter.
    - unfold RootKind.anchor in Base |- *. rewrite Adapter in Base |- *.
      destruct Base as (pl & i & pc & P & E & F & D & R & L & C & X & M & U & T & H & Keep).
      exists pl,i,pc. repeat (split; [assumption|]). intros x Range. rewrite Same,Sent,Keep; assumption || reflexivity.
    - intros _ _. exact Frame.
    - left. split; [exact Start|apply running; eauto]. }
  destruct (release pop); [exact Done|exists l; split; [apply rt_refl|exact Done]].
Qed.
End Finish.
