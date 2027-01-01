(** The library adapter returns a packet to the buffered caller. The caller checks the reply before it reads
    the result or restores the next instruction. *)

From Stdlib Require Import List ZArith Lia Relations.
From Nanofil Require Import Syntax Values Semantics ExternalMachine.
From Backend Require Import SelectTerms Regs Amd64Machine Amd64File Amd64AuditCompiler Amd64StaticUsesLines Located
  Gimso SelectRep SelectStack SelectCall SelectDriver SelectInv SelectRetained SelectProjection
  SelectRuntime SelectFramedSafety SelectImportRoots SelectImport SelectImportEntry SelectStubRoots
  SelectImportResult OpenLocated OpenReplay SelectRouting SelectAdapterFrame SelectAdapterCopy
  SelectImportLane Amd64Labels Amd64ProcedureLoop Amd64LoopGuard.
From Backend Require SelectLibrary SelectFreeLocated OutsidePaid BufferedSplitRestore PacketGeneric BufferedBase BufferedFrame BufferedChannel BufferedOrigin FixedSender BufferEntry Ledger
  ExitHistory SelectRun ColdLinked.
Import ListNotations.
Local Open Scope Z_scope.
Theorem back {extra} {how:BufferedOrigin.binding} (L:LinkedIR.links) w md os {rt} (a : addresses rt (output_lines os)) ge (route:routing a) c root l site b xs o m parent before
    pl rc ls K ro arrays k entry symbol v dest pc exc retok finish :
  let base := call_machine c in let lf := lc_frame l in let f := lf_fn lf in
  let inner := mkFunctionCall symbol (callee b) xs (lc_mem l) entry in
  let links := frame_link rc parent :: ls in let cs := waiting_calls l site in
  let F := SelectContext.Context base (BufferedOrigin.lent c) k links (local_projection md cs links (lc_mem l) base entry) K ro arrays (args_of (callee b)) in
  let D := snapshot md cs links c inner (registered_frame w) (reserved entry) K in
  let lo := layout_of md in let pm := lo_place lo f in let E := ColdLinked.framed extra L in
  let lines := copy_lines rc dest exc retok finish in let last := (pc + length lines)%nat in
  let resume := resume_frame_at site lf (lf_store lf) in
  program_ok md ge -> BufferedBase.setup w md c root -> FixedSender.ready w md c how -> BufferedBase.anchor w md os a how c root before -> callers_linked w (call_machine root) entry entry -> honest w rt -> open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  returns_outside a c /\ BufferedBase.support w md os a route c -> (exists start, label_pc (output_lines os) (call_label c) = Some start) ->
  SelectInv.frame_ready l -> balance w true c lf (lc_callers l) (lc_mem l) -> open_reached E md ge c l -> Ledger.account w (call_memory c) (lc_mem l) ->
  (local_objects f <> [] -> 2^47 <= fst (local_space w) /\ stable w) ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc -> rc_framed rc = true ->
  dynamic_home pm rc dest -> site_result site = binding_of rc dest ->
  active_frame w md os a root parent l before -> FixedSender.backed c before ->
  suspended md (call_machine root) (lc_callers l) parent before ls rc entry entry -> stack entry + 8 + 0 = stack before ->
  chain md (call_machine root) cs entry entry links -> retained_on w md c l entry K ro arrays ->
  (forall x, stack before <= x < stack base+8 -> ~ reserved entry x) ->
  (chain md (call_machine root) (lc_callers l) parent before ls /\ waiting_all w md K (lc_mem l) ro before (lc_callers l) ls /\ metadata_kept w base before) ->
  (forall p, BufferedFrame.window c root p -> bytes entry p = bytes before p) ->
  indirect_site ge (config_of lo l) site -> SelectLocalState.live w md c l before ->
  map_option (arg_x ge (view pm (lf_store lf))) (site_args site) = Some xs ->
  L ge (site_name site) = None ->
  (is_free_name (site_name site) = false -> forall d, saved_row cs d -> InitialCaps.sources_ok ge (map Values.WPtr extra ++ xs)%list (lc_mem l)) ->
  valid_context w F inner -> SelectLibrary.library_delivery F (rebind w D) inner k v site o m ->
  (if is_free_name (site_name site) then SelectFreeLocated.success ge l site xs m /\ fn_ret (call_function inner) = RVoid
   else LinkedIR.accepted E ge site xs (lc_mem l) o m) ->
  unique_labels (output_lines os) = true -> placed_at (output_lines os) pc lines ->
  (forall i, (pc <= i < last)%nat -> cuts os md i = false) -> channel_exit md os resume (lc_callers l) last ->
  run_by route (OutsideStep:=E) BufferEntry.owned (BufferedBase.checked E w ge) ge lo (cuts os md)
    (BufferedBase.either w md os a how E ge route c) c (cuts os md pc) l pc v.
Proof.
  intros base lf f inner links cs F D lo pm E lines last resume Program Ready Facts Anchor Links Honest Reach Replay Outside Origin Control Reserve Actual Trace Laws
    Plan Ctx Framed Home Res State Back Saved Pos Child Prior Away Frames Window Site LocalState Args Link Source Context Delivery Safe Unique Here Inside Exit.
  destruct (OutsidePaid.paid (extra:=extra) w c L ge l site xs o m Link (conj (proj1 Replay) (proj1 (proj2 Replay))) Source
    ltac:(destruct (is_free_name (site_name site)); [exact (proj1 Safe)|exact (conj (ColdLinked.linked extra L _ _ _ _ _ _ (proj1 Safe)) (proj2 Safe))]))
    as (Paid & Keep & OldKeep & Bank & Advance & Stacks & Room).
  destruct Delivery as (J & flags & sizes & _ & Return & Nodes & Clear & Payload & Rest).
  destruct (BufferedSplitRestore.restore_with w md os a c root l site b xs m parent before pl rc ls K ro arrays k entry symbol v false
    (fun J flags => exists body, SelectIndirectLink.library_payload w J m flags inner v (site_result site) body o)
    Ready Links Plan Ctx Framed State Back Saved Pos Child Prior Away Frames (SelectFreeLocated.invocation _ _ _ _ Site) LocalState
    (fun _ => Keep) (fun H _ => Room (proj1 (Laws H)) (proj2 (Laws H))) OldKeep Context
    (ex_intro _ J (ex_intro _ flags (ex_intro _ sizes (conj Return (conj Nodes (conj Payload Rest)))))) Stacks)
    as (Bytes & Current & Map & Old & K' & ro' & arrays' & Waiting & Saved' & Restored & World & Scan & Lock & Space & body & Words).
  pose proof (BufferedBase.private_root _ _ _ _ Ready) as (_ & _ & Thread & _).
  refine (PacketGeneric.resume_generic w md os a ge route c root l site xs o m v entry parent pl rc ls K' ro' arrays' dest inner body pc exc retok finish
    _ Program Ready Reach Replay Control Restored Site Args Safe Plan Ctx Framed Home Res (Current (fun _ => false))
    Map Old Waiting Saved' World (linked_origins _ _ Honest) Scan Lock (eq_trans (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Child))) Thread) Clear Words Unique Here Inside _).
  intros st t next Path History Frame Mapped Active Copy Step [Resumed LocalNext].
  assert (End : forall j, item_start os md j -> BufferedBase.state w md os a how E ge route c [] next j t).
  { intros j Start. exists root. split.
    - constructor; try assumption.
      + apply (BufferedFrame.carry _ _ _ _ _ _ _ _ _ Anchor).
        destruct (BufferedFrame.shape _ _ _ _ _ _ _ _ Anchor) as (_ & _ & _ & _ & _ & _ & Intact).
        intros p Range. rewrite Copy,Bytes,Window by exact Range. now apply Intact.
      + intros _. exact Frame.
      + left. split; [exact Start|apply running; eauto].
      + exact (Bank Reserve).
    - split; [|exact (Ledger.advance _ _ _ _ Trace Paid)].
      destruct Actual as (fuel & init & first & Neg & Begin & Run). exists fuel,init,first.
      split; [exact Neg|]. split; [exact Begin|eapply rt_trans; [exact Run|now apply rt_step]]. }
  pose proof (BufferedChannel.channel how E w md os a ge route c next last t Exit End) as Run.
  apply as_tree in Run. apply as_tree. eapply SelectRun.carry_path with (root:=next); [| | |exact Run|apply rt_refl].
  - auto.
  - auto.
  - contradiction.
Qed.
