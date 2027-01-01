(** The generic adapter returns a single cell. The caller copies it while
    keeping both the private frame and the public packet intact. *)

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
From Backend Require Import SelectIndirectLink SelectStack SelectAdapterCopy Amd64Labels Amd64LoopGuard.
From Backend Require Receipt BufferedChannel PacketGeneric BufferEntry SelectRun.
Import ListNotations.
Local Open Scope Z_scope.
Theorem back {extra how} (L:LinkedIR.links) w md os {rt} (a : addresses rt (output_lines os)) ge (route:routing a) c root l site b xs o m parent before
    pl rc ls K ro arrays k entry symbol v dest pc exc retok finish dst :
  let base := call_machine c in let lf := lc_frame l in let f := lf_fn lf in
  let inner := mkFunctionCall symbol (callee b) xs (lc_mem l) entry in
  let links := frame_link rc parent :: ls in let cs := waiting_calls l site in
  let F := Context base (BufferedOrigin.lent c) k links (local_projection md cs links (lc_mem l) base entry) K ro arrays (args_of (callee b)) in
  let D := snapshot md cs links c inner (registered_frame w) (reserved entry) K in
  let lo := layout_of md in let pm := lo_place lo f in let E := LinkedIR.E_link_roots extra L in
  let lines := copy_lines rc dest exc retok finish in let last := (pc + length lines)%nat in
  let resume := resume_frame_at site lf (lf_store lf) in
  FixedSender.ready w md c how -> BufferedBase.anchor w md os a how c root before ->
  callers_linked w (call_machine root) entry entry -> (forall x, BufferedFrame.window c root x -> bytes entry x = bytes before x) ->
  program_ok md ge -> BufferedBase.setup w md c root -> honest w rt -> open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  returns_outside a c /\ BufferedBase.support w md os a route c -> (exists start, label_pc (output_lines os) (call_label c) = Some start) ->
  SelectInv.frame_ready l -> balance w true c lf (lc_callers l) m -> Ledger.account w (call_memory c) (lc_mem l) -> open_reached E md ge c l ->
  (local_objects f <> [] -> 2^47 <= fst (local_space w) /\ stable w) ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc -> rc_framed rc = true ->
  dynamic_home pm rc dest -> site_result site = binding_of rc dest ->
  active_frame w md os a root parent l before -> FixedSender.backed c before ->
  suspended md (call_machine root) (lc_callers l) parent before ls rc entry entry -> stack entry + 8 + 0 = stack before ->
  chain md (call_machine root) cs entry entry links -> retained_on w md c l entry K ro arrays ->
  (forall x, stack before <= x < stack base+8 -> ~ reserved entry x) ->
  (chain md (call_machine root) (lc_callers l) parent before ls /\ waiting_all w md K (lc_mem l) ro before (lc_callers l) ls /\ metadata_kept w base before) ->
  indirect_site ge (config_of lo l) site -> SelectLocalState.live w md c l before ->
  map_option (arg_x ge (view pm (lf_store lf))) (site_args site) = Some xs ->
  is_free_name (site_name site) = false -> SelectLibraryLocals.scoped cs (lc_mem l) m ->
  valid_context w F inner -> Receipt.receipt E w ge dst F D inner k v site o m ->
  unique_labels (output_lines os) = true -> placed_at (output_lines os) pc lines ->
  (forall i, (pc <= i < last)%nat -> cuts os md i = false) -> channel_exit md os resume (lc_callers l) last ->
  run_by route (OutsideStep:=E) BufferEntry.owned (BufferedBase.checked E w ge) ge lo (cuts os md)
    (BufferedBase.either w md os a how E ge route c) c (cuts os md pc) l pc v.
Proof.
  intros base lf f inner links cs F D lo pm E lines last resume Facts Anchor Links Sent Program Ready Honest Reach Replay Outside Origin Control Reserve Trace Actual Laws
    Plan Ctx Framed Home Res State Back Saved Pos Child Prior Away Frames Site LocalState Args Ordinary Keep Context Reply Unique Here Inside Exit.
  destruct Reply as (ys & conv & raw & fr & fuel & ir & J & flags & arr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Cont & Rest & Linked &
    (Zero & Size & Cell) & Heap & Lock0 & Map0 & Limit & Slots & Held & Safe & Paid).
  pose proof (FastRoom.pending c w (lc_mem l) m Paid) as Room.
  assert (Delivery : SelectIndirectExit.returned_at F (rebind w D) inner k v site o m false).
  { exists J,flags,arr. refine (conj Rest (conj Linked (conj (ex_intro _ raw (conj Zero (conj Size Cell)))
      (conj Heap (conj Lock0 (conj Map0 (conj Limit (conj Slots (conj Held _))))))))).
    change (preserves w (lc_mem l) m). intros High Stable n _.
    specialize (Room High Stable _ n (Z.le_refl _)). now rewrite <- surjective_pairing in Room. }
  assert (OldKeep : SelectLibraryLocals.scoped (lc_callers l) (lc_mem l) m).
  { intros b0 n (k0 & lf0 & pd & x & z & At & More). apply Keep. now exists (S k0),lf0,pd,x,z. }
  assert (Stacks : forall d e, object_region d (m_regions (lc_mem l)) = Some (mkRegion d e Stack Live) ->
    object_region d (m_regions m) = Some (mkRegion d e Stack Live)).
  { intros d e Found. apply (proj1 (LinkedIR.lifetimes site (lc_mem l) _ m (proj2 Safe (conj (proj1 Replay) (proj1 (proj2 Replay))))) d _ Found). left. discriminate. }
  destruct (BufferedSplitRestore.restore_scoped w md os a c root l site b xs o m parent before pl rc ls K ro arrays k entry symbol v false
    Ready Links Plan Ctx Framed State Back Saved Pos Child Prior Away Frames (SelectFreeLocated.invocation _ _ _ _ Site) LocalState
    (fun _ => Keep) (fun H _ => FastRoom.pending c w _ _ Paid (proj1 (Laws H)) (proj2 (Laws H))) OldKeep Context Delivery Stacks)
    as (Same & Current & Map & Old & K' & ro' & arrays' & Waiting & Saved' & Restored & World & Scan & Lock & Space & body & Clear & Length & Words).
  assert (Anchor' : BufferedBase.anchor w md os a how c root v).
  { apply (BufferedFrame.carry _ _ _ _ _ _ _ _ _ Anchor). intros x X.
    rewrite Same,Sent by assumption. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (BufferedFrame.shape _ _ _ _ _ _ _ _ Anchor)))))) x X). }
  refine (PacketGeneric.resume_generic w md os a ge route c root l site xs o m v entry parent pl rc ls K' ro' arrays' dest inner body pc exc retok finish
    _ Program Ready Reach Replay Control Restored Site Args ltac:(rewrite Ordinary; exact Safe) Plan Ctx Framed Home Res (Current (fun _ => false))
    Map Old Waiting Saved' World (linked_origins _ _ Honest) Scan Lock _ (clear_bit _ Clear) (conj (exact_space _ _ Length) Words) Unique Here Inside _).
  - exact (eq_trans (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Child))) (proj1 (proj2 (proj2 (BufferedBase.private_root _ _ _ _ Ready))))).
  - intros st t next Path History Frame Mapped Active Window Step [Resumed LocalNext].
    assert (At : BufferedBase.anchor w md os a how c root t).
    { apply (BufferedFrame.carry _ _ _ _ _ _ _ _ _ Anchor'). intros x X.
      rewrite Window by assumption. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (BufferedFrame.shape _ _ _ _ _ _ _ _ Anchor')))))) x X). }
    apply as_tree. refine (SelectRun.carry_path a E E _ _ BufferedChannel.no_return _ _ _ _ _ (BufferedBase.either w md os a how E ge route c) _ next _ _ _ _ _ _ _ _ _); [| | |apply as_tree, (BufferedChannel.channel how E w md os a ge route c next last t Exit)|apply rt_refl].
    + auto.
    + auto.
    + contradiction.
    + intros j Start. exists root. split.
      * constructor; try assumption; [intros _; exact Frame|left; split; [exact Start|apply running; eauto]].
      * split; [eapply extend_run; [exact Actual|now apply rt_step]|exact (Ledger.advance _ _ _ _ Trace Paid)].
Qed.
