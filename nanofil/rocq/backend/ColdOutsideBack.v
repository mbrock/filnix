(** The library adapter returns a packet to the fixed caller. The caller checks the reply before it reads
    the result or restores the next instruction. *)

From Stdlib Require Import List ZArith Lia Relations.
From Nanofil Require Import Syntax Values Semantics ExternalMachine.
From Backend Require Import SelectTerms Regs Amd64File Amd64AuditCompiler Amd64StaticUsesLines Located
  Gimso SelectRep SelectStack SelectCall SelectDriver SelectInv SelectRetained SelectProjection
  SelectRuntime SelectFramedSafety SelectImportRoots SelectImport SelectImportEntry SelectStubRoots
  SelectImportResult OpenLocated OpenReplay SelectRouting SelectAdapterFrame SelectAdapterCopy
  SelectImportLane Amd64Labels Amd64ProcedureLoop Amd64LoopGuard.
From Backend Require SelectLibrary SelectFreeLocated OutsideRestore OutsidePaid IndirectResume Lift
  ExitHistory SelectRun ColdLinked.
Import ListNotations.
Local Open Scope Z_scope.
Theorem back {extra} {result:FileCall.exit_contract} (L:LinkedIR.links) w md os {rt} (a : addresses rt (output_lines os)) ge (route:routing a) c l site b xs o m parent before
    pl rc ls K ro arrays k entry symbol v dest pc exc retok finish :
  let base := call_machine c in let lf := lc_frame l in let f := lf_fn lf in
  let inner := mkFunctionCall symbol (callee b) xs (lc_mem l) entry in
  let links := frame_link rc parent :: ls in let cs := waiting_calls l site in
  let F := import_context md c l site b k entry links K ro arrays in
  let D := snapshot md cs links c inner (registered_frame w) (reserved entry) K in
  let lo := layout_of md in let pm := lo_place lo f in let E := ColdLinked.framed extra L in
  let lines := copy_lines rc dest exc retok finish in let last := (pc + length lines)%nat in
  let resume := resume_frame_at site lf (lf_store lf) in
  program_ok md ge -> ready w md c -> honest w rt -> open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  returns_outside a c /\ services route w md c -> (exists start, label_pc (output_lines os) (call_label c) = Some start) ->
  SelectInv.frame_ready l -> balance w true c lf (lc_callers l) (lc_mem l) -> ExitHistory.trace w (LinkedIR.E_link_roots extra L) (call_memory c) (lc_mem l) ->
  (local_objects f <> [] -> 2^47 <= fst (local_space w) /\ stable w) ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc -> rc_framed rc = true ->
  dynamic_home pm rc dest -> site_result site = binding_of rc dest ->
  active_frame w md os a c parent l before -> backed c before ->
  suspended md base (lc_callers l) parent before ls rc entry entry -> stack entry + 8 + 0 = stack before ->
  chain md base cs entry entry links -> retained_on w md c l entry K ro arrays ->
  (forall x, stack before <= x < stack base+8 -> ~ reserved entry x) ->
  SelectLibraryLocals.prior_frames w md c l parent before ls K ro ->
  indirect_site ge (config_of lo l) site -> SelectLocalState.live w md c l before ->
  map_option (arg_x ge (view pm (lf_store lf))) (site_args site) = Some xs ->
  L ge (site_name site) = None ->
  (is_free_name (site_name site) = false -> forall d, saved_row cs d -> InitialCaps.sources_ok ge (map Values.WPtr extra ++ xs)%list (lc_mem l)) ->
  valid_context w F inner -> SelectLibrary.library_delivery F (rebind w D) inner k v site o m ->
  (if is_free_name (site_name site) then SelectFreeLocated.success ge l site xs m /\ fn_ret (call_function inner) = RVoid
   else LinkedIR.accepted E ge site xs (lc_mem l) o m) ->
  unique_labels (output_lines os) = true -> placed_at (output_lines os) pc lines ->
  (forall i, (pc <= i < last)%nat -> cuts os md i = false) -> channel_exit md os resume (lc_callers l) last ->
  run_by route (OutsideStep:=E) FileCall.owned result ge lo (cuts os md)
    (rep os md (Lift.recorded (extra:=extra) w L (inv_by w md os a ge true route))) c (cuts os md pc) l pc v.
Proof.
  intros base lf f inner links cs F D lo pm E lines last resume Program Ready Honest Reach Replay Outside Origin Control Reserve Trace Laws
    Plan Ctx Framed Home Res State Back Saved Pos Child Prior Away Frames Site LocalState Args Link Source Context Delivery Safe Unique Here Inside Exit.
  destruct (OutsidePaid.paid (extra:=extra) w c L ge l site xs o m Link (conj (proj1 Replay) (proj1 (proj2 Replay))) Source
    ltac:(destruct (is_free_name (site_name site)); [exact (proj1 Safe)|exact (conj (ColdLinked.linked extra L _ _ _ _ _ _ (proj1 Safe)) (proj2 Safe))]))
    as (Paid & Keep & OldKeep & Bank & Advance & Stacks & Room).
  destruct (OutsideRestore.restore_with_room w md os a c l site b xs o m parent before pl rc ls K ro arrays k entry symbol v
    Ready Plan Ctx Framed State Back Saved Pos Child Prior Away Frames (SelectFreeLocated.invocation _ _ _ _ Site) LocalState
    (fun _ => Keep) (fun H _ => Room (proj1 (Laws H)) (proj2 (Laws H))) OldKeep Context Delivery Stacks)
    as (Current & Map & Old & K' & ro' & arrays' & Waiting & Saved' & Restored & World & Scan & Lock & Space & Clear & body & Words).
  refine (IndirectResume.resume_generic w md os a ge route c l site xs o m v entry parent pl rc ls K' ro' arrays' dest inner body pc exc retok finish
    _ Program Ready Reach Replay Control Restored Site Args Safe Plan Ctx Framed Home Res (Current (fun _ => false))
    Map Old Waiting Saved' World (linked_origins _ _ Honest) Scan Lock (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Child))) Clear Words Unique Here Inside _).
  intros st t next Path History Frame Mapped Active [Resumed LocalNext].
  assert (Run : run_by route (OutsideStep:=E) FileCall.owned result ge lo (cuts os md)
    (region_post m (rep os md (inv_by w md os a ge true route))) c (cuts os md last) next last t).
  { refine (finish_channel_by (result:=result) (OutsideStep:=E) w md os a ge true route c next last t Exit _).
    intros j Start. constructor; try assumption; [apply running; eauto|exact (Bank Reserve)]. }
  apply as_tree in Run. apply as_tree.
  refine (SelectRun.carry_path a E E _ _ _ _ _ _ _ _ _ _ next _ _ _ _
    (fun _ _ _ _ _ e => e) _ (fun _ _ _ _ _ e => e) Run (rt_refl _ _ _)).
  intros z j u _ [Same [At Inv]]. exact (conj At (conj (ExitHistory.same _ _ _ _ _ (Advance Trace) Same) Inv)).
Qed.
