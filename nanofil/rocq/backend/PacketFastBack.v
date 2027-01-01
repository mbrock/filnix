(** A fast return restores the saved frame before the caller resumes. The caller may still need to install
    the lower bound of a returned pointer. *)

From Stdlib Require Import List ZArith Lia Relations.
From Nanofil Require Import Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import SelectTerms Regs Amd64Word Amd64Machine Amd64File Amd64AuditCompiler
  Amd64StaticUsesLines Located Gimso SelectRep SelectCall SelectDriver SelectInv SelectRetained
  SelectRuntime SelectFramedSafety SelectImportRoots SelectImport SelectImportEntry SelectStubRoots
  SelectImportResult OpenIR OpenLocated OpenReplay SelectRouting SelectImportLane Amd64ProcedureLoop
  SelectResult.
From Backend Require Import SelectContext SelectProjection SelectTrack.
From Backend Require SelectFreeLocated FastRoom Ledger History PacketPending SelectIndirectRun
  SelectIndirectExit SelectRelease BufferedBase BufferedFrame BufferedOrigin BufferedSplitRestore FixedSender.
Import ListNotations.
Local Open Scope Z_scope.
Theorem back {extra how} (L:LinkedIR.links) w md os {rt} (a : addresses rt (output_lines os)) ge (route:routing a) c root l site b xs ys o m parent before
    pl rc ls K ro arrays k entry symbol v dest pc dst :
  let base := call_machine c in let lf := lc_frame l in let f := lf_fn lf in
  let inner := mkFunctionCall symbol (callee b) ys (lc_mem l) entry in
  let links := frame_link rc parent :: ls in let cs := waiting_calls l site in
  let F := Context base (BufferedOrigin.lent c) k links (local_projection md cs links (lc_mem l) base entry) K ro arrays (args_of (callee b)) in
  let D := snapshot md cs links c inner (registered_frame w) (lent inner) K in
  let lo := layout_of md in let pm := lo_place lo f in let E := LinkedIR.E_link_roots extra L in
  FixedSender.ready w md c how -> BufferedBase.anchor w md os a how c root before ->
  callers_linked w (call_machine root) entry entry -> (forall x, BufferedFrame.window c root x -> bytes entry x = bytes before x) ->
  program_ok md ge -> BufferedBase.setup w md c root -> honest w rt -> open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  returns_outside a c /\ BufferedBase.support w md os a route c -> (exists start, label_pc (output_lines os) (call_label c) = Some start) ->
  SelectInv.frame_ready l -> balance w true c lf (lc_callers l) m -> Ledger.account w (call_memory c) (lc_mem l) -> open_reached E md ge c l ->
  (local_objects f <> [] -> 2^47 <= fst (local_space w) /\ stable w) ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc -> rc_framed rc = true ->
  dynamic_home pm rc dest -> site_result site = binding_of rc dest ->
  active_frame w md os a root parent l before -> FixedSender.backed c before ->
  suspended md (call_machine root) (lc_callers l) parent before ls rc entry entry -> stack entry + 8 + SelectRelease.packet_bytes inner = stack before ->
  chain md (call_machine root) cs entry entry links -> retained_on w md c l entry K ro arrays ->
  (forall x, stack before <= x < stack base+8 -> ~ lent inner x) ->
  (chain md (call_machine root) (lc_callers l) parent before ls /\ waiting_all w md K (lc_mem l) ro before (lc_callers l) ls /\ metadata_kept w base before) ->
  indirect_site ge (config_of lo l) site -> SelectLocalState.live w md c l before ->
  map_option (arg_x ge (view pm (lf_store lf))) (site_args site) = Some xs ->
  is_free_name (site_name site) = false -> SelectLibraryLocals.scoped cs (lc_mem l) m ->
  valid_context w F inner -> delivered_open_with E F (rebind w D) dst inner k v o m ->
  LinkedIR.accepted E ge site xs (lc_mem l) (observed (site_result site) o) m -> History.paid w (lc_mem l) m ->
  compatible_result (fn_ret (callee b)) (Abi.result_ret (site_result site)) -> 0 <= SelectRelease.packet_bytes inner <= stack_slack - 16 ->
  resume_suffix md os pc -> (forall st, let next := resume_at l site m st in
    channel_window md os (lc_frame next) (lc_callers next) rc (channels_of dest) (SelectRelease.packet_bytes inner) pc /\ exists x, SelectDriver.site os md x next pc) ->
  exists next, open_lstep E ge lo l next /\ BufferedBase.either w md os a how E ge route c c next pc v.
Proof.
  intros base lf f inner links cs F D lo pm E Facts Anchor Links Sent Program Ready Honest Reach Replay Outside Origin Control Reserve Trace Actual Laws
    Plan Ctx Framed Home Res State Back Saved Pos Child Prior Away Frames Site LocalState Args Ordinary Keep Context Reply Safe Paid Match Room Return Window.
  assert (Delivery : SelectIndirectExit.returned_at F (rebind w D) inner k v site o m true).
  { destruct Reply as (fr & fuel & ir & J & flags & arr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rest).
    now exists J,flags,arr. }
  assert (OldKeep : SelectLibraryLocals.scoped (lc_callers l) (lc_mem l) m).
  { intros b0 n (k0 & lf0 & pd & x & z & At & More). apply Keep. now exists (S k0),lf0,pd,x,z. }
  assert (Stacks : forall d e, object_region d (m_regions (lc_mem l)) = Some (mkRegion d e Stack Live) ->
    object_region d (m_regions m) = Some (mkRegion d e Stack Live)).
  { intros d e Found. apply (proj1 (LinkedIR.lifetimes site (lc_mem l) _ m (proj2 Safe (conj (proj1 Replay) (proj1 (proj2 Replay))))) d _ Found). left. discriminate. }
  destruct (BufferedSplitRestore.restore_scoped w md os a c root l site b ys o m parent before pl rc ls K ro arrays k entry symbol v true
    Ready Links Plan Ctx Framed State Back Saved Pos Child Prior Away Frames (SelectFreeLocated.invocation _ _ _ _ Site) LocalState
    (fun _ => Keep) (fun H _ => FastRoom.pending c w _ _ Paid (proj1 (Laws H)) (proj2 (Laws H))) OldKeep Context Delivery Stacks)
    as (Same & Current & Map & Old & K' & ro' & arrays' & Waiting & Saved' & Restored & World & Scan & Lock & Space & Words & Root).
  assert (Anchor' : BufferedBase.anchor w md os a how c root v).
  { apply (BufferedFrame.carry _ _ _ _ _ _ _ _ _ Anchor). intros x X.
    rewrite Same,Sent by assumption. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (BufferedFrame.shape _ _ _ _ _ _ _ _ Anchor)))))) x X). }
  assert (OpenSite : open_site ge (config_of lo l) site).
  { right. apply ordinary_site. exact (conj Site Ordinary). }
  assert (FastRegs : FileCall.registers K' ro' m (fn_ret (callee b)) k v o).
  { unfold FileCall.returned_words in Words. cbn [call_function] in Words.
    destruct Match as [Eq|[[Eq _]|[Eq _]]]; rewrite Eq in Words |- *; try exact Words.
    destruct (site_result site); exact Words. }
  pose proof (SelectIndirectRun.read_fast K' ro' m _ _ k v o Match FastRegs) as Read.
  assert (Ty : Abi.result_ret (site_result site) = type_of rc dest) by (rewrite Res; destruct dest as [[[d|]|d]|p d|]; reflexivity).
  rewrite Ty in Read.
  assert (Held : forall p, observed (site_result site) o = Ret (WPtr p) -> home_lower w K' m ro' v (get_reg S64 RCX v) (ptr_cap p)).
  { intros p Eq. assert (o = Ret (WPtr p)).
    { destruct (site_result site) as [|d ty|]; try exact Eq. destruct ty; try exact Eq.
      destruct o as [[x| |]| | | | | | | |]; exact Eq || discriminate. }
    subst o. exact Root. }
  destruct (PacketPending.resume_fast w md os a route ge c root l site xs (observed (site_result site) o) m v entry parent pl rc ls K' ro' arrays' dest k pc (SelectRelease.packet_bytes inner) Reserve Facts Anchor' Program Ready
    Reach Replay Outside Origin Control Restored OpenSite Args Safe Plan Ctx Framed Home Res Room Current Map Old Waiting
    Saved' World Scan Lock (linked_origins _ _ Honest) Read Held Return Window) as (next & Memory & Step & Point & Inv).
  exists next. split; [exact Step|]. split; [reflexivity|]. split; [exact Point|].
  assert (Path : open_reached E md ge c next) by (eapply extend_run; [exact Actual|now apply rt_step]).
  assert (Account : Ledger.account w (call_memory c) (lc_mem next)) by (rewrite Memory; exact (Ledger.advance _ _ _ _ Trace Paid)).
  destruct dest as [[d|d]|p d|e g]; [left|right; exists d|left|left]; exists root; auto.
Qed.
