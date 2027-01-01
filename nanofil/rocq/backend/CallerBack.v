(** When a remote adapter returns, the caller still owns its saved frame. The reply size determines whether
    the caller can copy the result and resume. *)

From Stdlib Require Import List ZArith Lia Relations.
From Nanofil Require Import Syntax Memory Semantics ExternalMachine.
From Backend Require Import SelectTerms Regs Amd64File Amd64AuditCompiler Amd64StaticUsesLines Located
  Gimso SelectRep SelectStack SelectCall SelectDriver SelectInv SelectRetained SelectRuntime
  SelectFramedSafety SelectImportRoots SelectImport SelectImportEntry SelectStubRoots SelectIndirectLink
  SelectImportResult OpenLocated OpenReplay SelectRouting SelectAdapterFrame SelectAdapterCopy
  SelectImportLane Amd64Labels Amd64ProcedureLoop Amd64LoopGuard.
From Backend Require SelectLibrary SelectFreeLocated OutsideRestore FastRoom IndirectResume Lift
  ExitHistory SelectRun Receipt.
Import ListNotations.
Local Open Scope Z_scope.
Theorem back {extra} {result:FileCall.exit_contract} (L:LinkedIR.links) (E:OpenIR.effect) (Erase:LinkedIR.includes E (LinkedIR.E_link_roots extra L)) w md os {rt} (a : addresses rt (output_lines os)) ge (route:routing a) c l site b xs o m parent before
    pl rc ls K ro arrays k entry symbol v dest pc exc retok finish dst :
  let base := call_machine c in let lf := lc_frame l in let f := lf_fn lf in
  let inner := mkFunctionCall symbol (callee b) xs (lc_mem l) entry in
  let links := frame_link rc parent :: ls in let cs := waiting_calls l site in
  let F := import_context md c l site b k entry links K ro arrays in
  let D := snapshot md cs links c inner (registered_frame w) (reserved entry) K in
  let lo := layout_of md in let pm := lo_place lo f in
  let lines := copy_lines rc dest exc retok finish in let last := (pc + length lines)%nat in
  let resume := resume_frame_at site lf (lf_store lf) in
  program_ok md ge -> ready w md c -> honest w rt -> open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  returns_outside a c /\ services route w md c -> (exists start, label_pc (output_lines os) (call_label c) = Some start) ->
  SelectInv.frame_ready l -> balance w true c lf (lc_callers l) m -> ExitHistory.trace w (LinkedIR.E_link_roots extra L) (call_memory c) (lc_mem l) ->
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
  is_free_name (site_name site) = false -> SelectLibraryLocals.scoped cs (lc_mem l) m ->
  valid_context w F inner -> Receipt.receipt E w ge dst F D inner k v site o m ->
  unique_labels (output_lines os) = true -> placed_at (output_lines os) pc lines ->
  (forall i, (pc <= i < last)%nat -> cuts os md i = false) -> channel_exit md os resume (lc_callers l) last ->
  run_by route (OutsideStep:=E) FileCall.owned result ge lo (cuts os md)
    (rep os md (Lift.recorded (extra:=extra) w L (inv_by w md os a ge true route))) c (cuts os md pc) l pc v.
Proof.
  intros base lf f inner links cs F D lo pm lines last resume Program Ready Honest Reach Replay Outside Origin Control Reserve Trace Laws
    Plan Ctx Framed Home Res State Back Saved Pos Child Prior Away Frames Site LocalState Args Ordinary Keep Context Reply Unique Here Inside Exit.
  destruct Reply as (ys & conv & raw & fr & fuel & ir & J & flags & arr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Cont & Rest & Linked &
    (Zero & Size & Cell) & Heap & Lock0 & Map0 & Limit & Slots & Held & Safe & Paid).
  pose proof (ExitHistory.returned w _ _ _ _ _ _ _ _ Trace (conj (Erase _ _ _ _ _ _ (proj1 Safe)) (proj2 Safe)) Paid) as Advance.
  pose proof (FastRoom.pending c w (lc_mem l) m Paid) as Room.
  assert (Delivery : SelectLibrary.library_delivery F (rebind w D) inner k v site o m).
  { exists J,flags,arr. refine (conj Cont (conj Rest (conj Linked (conj (clear_bit _ Zero) (conj _
      (conj Heap (conj Lock0 (conj Map0 (conj Limit (conj Slots (conj Held _))))))))))).
    - exists raw. exact (conj (exact_space _ _ Size) Cell).
    - change (preserves w (lc_mem l) m). intros High Stable n _.
      specialize (Room High Stable _ n (Z.le_refl _)). now rewrite <- surjective_pairing in Room. }
  assert (OldKeep : SelectLibraryLocals.scoped (lc_callers l) (lc_mem l) m).
  { intros b0 n (k0 & lf0 & pd & x & z & At & More). apply Keep. now exists (S k0),lf0,pd,x,z. }
  assert (Stacks : forall d e, object_region d (m_regions (lc_mem l)) = Some (mkRegion d e Stack Live) ->
    object_region d (m_regions m) = Some (mkRegion d e Stack Live)).
  { intros d e Found. apply (proj1 (LinkedIR.lifetimes site (lc_mem l) o m (proj2 Safe (conj (proj1 Replay) (proj1 (proj2 Replay))))) d _ Found). left. discriminate. }
  destruct (OutsideRestore.restore_with_room w md os a c l site b xs o m parent before pl rc ls K ro arrays k entry symbol v
    Ready Plan Ctx Framed State Back Saved Pos Child Prior Away Frames (SelectFreeLocated.invocation _ _ _ _ Site) LocalState
    (fun _ => Keep) (fun H _ => Room (proj1 (Laws H)) (proj2 (Laws H))) OldKeep Context Delivery Stacks)
    as (Current & Map & Old & K' & ro' & arrays' & Waiting & Saved' & Restored & World & Scan & Lock & Space & Clear & body & Words).
  refine (IndirectResume.resume_generic w md os a ge route c l site xs o m v entry parent pl rc ls K' ro' arrays' dest inner body pc exc retok finish
    _ Program Ready Reach Replay Control Restored Site Args ltac:(rewrite Ordinary; exact Safe) Plan Ctx Framed Home Res (Current (fun _ => false))
    Map Old Waiting Saved' World (linked_origins _ _ Honest) Scan Lock (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Child))) Clear Words Unique Here Inside _).
  intros st t next Path History Frame Mapped Active [Resumed LocalNext].
  assert (Run : run_by route (OutsideStep:=E) FileCall.owned result ge lo (cuts os md)
    (region_post m (rep os md (inv_by w md os a ge true route))) c (cuts os md last) next last t).
  { refine (finish_channel_by (result:=result) (OutsideStep:=E) w md os a ge true route c next last t Exit _).
    intros j Start. constructor; try assumption; apply running; eauto. }
  apply as_tree in Run. apply as_tree.
  refine (SelectRun.carry_path a E E _ _ _ _ _ _ _ _ _ _ next _ _ _ _
    (fun _ _ _ _ _ e => e) _ (fun _ _ _ _ _ e => e) Run (rt_refl _ _ _)).
  intros z j u _ [Same [At Inv]]. exact (conj At (conj (ExitHistory.same _ _ _ _ _ Advance Same) Inv)).
Qed.
