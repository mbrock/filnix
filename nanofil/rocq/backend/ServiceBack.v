(** The caller copies the packet before the next instruction can read
    the result. At that cut the service takes its IR step. The next
    instruction receives the frame and history of that same reply. *)
From Stdlib Require Import List ZArith Relations.
From Nanofil Require Import Syntax Values Memory Semantics Machine ExternalMachine Identity.
From Backend Require Import Regs Amd64Word Amd64Compiled Amd64Flow SelectFile Amd64Machine Amd64Procedure Amd64File Amd64AuditCompiler Amd64StaticUsesLines
  Amd64Labels Amd64ProcedureLoop Amd64LoopGuard Located Gimso SelectTerms SelectRep SelectStack
  SelectCall SelectDriver SelectInv SelectRetained SelectProjection SelectRuntime SelectFramedSafety
  SelectImportRoots SelectImport SelectImportEntry SelectStubRoots SelectImportResult SelectRouting
  SelectAdapterFrame SelectAdapterCopy SelectImportLane OpaqueService.
From Backend Require ServiceCopy ServiceConsumer ServiceBoundary ServiceReach ServiceTyped SelectTyped
  OpaqueSite OpaqueRoute SelectAdapterCall SelectLibrary OutsideRestore IndirectResume SelectRun ExitHistory SharedExit SelectFamilies
  BufferedOrigin PacketRoot PrivateHeap SelectLibraryLocals SelectFreeHeap FastRoom History ServiceFree SelectWindows.
Import ListNotations.
Local Open Scope Z_scope.

(** The caller knows where execution resumes before the helper runs.
    Only the step that binds the actual reply must establish the next
    obligation. A refusal never enters this continuation. *)
Definition continues extra svc L w md os {rt} (a : addresses rt (output_lines os)) ge (route:routing a)
    c l s parent pc (P : lconfig -> nat -> machine -> Prop) :=
  let E := ServiceBoundary.effect extra svc L in
  item_start os md pc /\ forall ev st t, let next := resume_at l s (after ev) st in
    ServiceCopy.continuation l ev = s -> lstep_with extra E svc ge (layout_of md) (Some ev) l next ->
    ServiceReach.cut extra svc L md ge w os a true (services route w md) [] c next pc t ->
    ExitHistory.trace w E (call_memory c) (lc_mem next) -> frame_ready next ->
    active_frame w md os a c parent next t -> reaches route c pc t -> P next pc t.

Lemma direct extra svc L w md os {rt} (a : addresses rt (output_lines os)) ge (route:routing a)
    c l s parent pc x leaf :
  let E := ServiceBoundary.effect extra svc L in
  let result := SharedExit.at_label_by (ServiceBoundary.runs extra svc L) E w ge c in
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  honest w rt -> lc_callers l = [] -> SelectFamilies.fam_return x = true ->
  SelectDriver.site os md x (resume_at l s (lc_mem l) (lf_store (lc_frame l))) pc ->
  stays_on route (emitted x) -> BufferedOrigin.fixed_buffer c = false -> PacketRoot.adapter c = false ->
  continues extra svc L w md os a ge route c l s parent pc
    (run_by route (OutsideStep:=E) FileCall.owned result ge (layout_of md) (cuts os md) leaf c false).
Proof.
  intros E result Built Unique Honest Empty Ret Site Stay Fixed Adapter.
  assert (Start : pc = start os x).
  { destruct (SelectFamilies.exit_spec _ Ret) as (n & eb & p & Act & _).
    destruct Site as (_ & _ & _ & Match). unfold matches in Match. rewrite Act in Match. exact (proj1 Match). }
  split; [exists x; exact (conj (proj1 Site) Start)|].
  intros ev st t next _ _ Cut Trace _ _ Reach.
  exact (ServiceConsumer.direct_at extra svc L w md os a ge c next leaf route x pc t Cut Trace Built Unique
    (linked_origins _ _ Honest) Ret Site (SelectWindows.cut_member os md x pc (proj1 Site) (or_introl Start))
    Reach Empty Stay Fixed Adapter).
Qed.

Theorem copy extra svc L w md os {rt} (a : addresses rt (output_lines os)) ge (route:routing a)
    c l ir ev e b parent before oldpc pl rc ls K ro arrays u v dst callpc tag sig exc retok finish P :
  let pc := S callpc in
  let root := call_machine c in let lf := lc_frame l in let f := lf_fn lf in
  let s := ServiceCopy.continuation l ev in let k := address_of a pc in
  let inner := invoke b (actual ev) (lc_mem l) u k in let entry := call_machine inner in
  let links := frame_link rc parent :: ls in let cs := waiting_calls l s in
  let F := import_context md c l s b k entry links K ro arrays in
  let D := snapshot md cs links c inner (registered_frame w) (reserved entry) K in
  let lo := layout_of md in let pm := lo_place lo f in let E := ServiceBoundary.effect extra svc L in
  let lines := copy_lines rc dst exc retok finish in let last := (pc + length lines)%nat in
  let result := SharedExit.at_label_by (ServiceBoundary.runs extra svc L) E w ge c in
  ServiceReach.cut extra svc L md ge w os a true (services route w md) [] c l oldpc before ->
  ExitHistory.trace w E (call_memory c) (lc_mem l) -> honest w rt -> frame_ready l ->
  (local_objects f <> [] -> 2^47 <= fst (local_space w) /\ stable w) ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc -> rc_framed rc = true ->
  dynamic_home pm rc dst -> dest ev = binding_of rc dst ->
  active_frame w md os a c parent l before ->
  suspended md root (lc_callers l) parent before ls rc entry entry -> stack entry + 8 + 0 = stack before ->
  chain md root cs entry entry links -> retained_on w md c l entry K ro arrays ->
  (forall z, stack before <= z < stack root+8 -> ~ reserved entry z) ->
  SelectLibraryLocals.prior_frames w md c l parent before ls K ro ->
  (forall d, saved_row cs d -> InitialCaps.sources_ok ge (map WPtr extra ++ actual ev)%list (lc_mem l)) ->
  valid_context w F inner -> OpaqueSite.early lo l ir -> returns extra svc ge ir ev e ->
  (m_regions (after ev) = m_regions (lc_mem l) \/ exists p, free_res p (lc_mem l) = Some (ok,after ev)) ->
  reaches route c callpc u -> nth_error (output_lines os) callpc = Some SelectAdapterCall.generic_line ->
  stays route SelectAdapterCall.generic_line u -> 16 <= base ev < 2^48 -> get_reg S64 RSI u = base ev ->
  Abi.call_signature (dest ev) (args ev) = Some sig -> OpaqueRoute.tagged u (base ev) tag -> tag <> sig ->
  OpaqueRoute.service a u (base ev) tag sig (symbol_name b) -> call_helper rt (symbol_name b) u = Some v ->
  SelectLibrary.library_delivery F (rebind w D) inner k v s (answer ev) (after ev) ->
  unique_labels (output_lines os) = true ->
  placed_at (output_lines os) pc lines -> (forall i, (pc <= i < last)%nat -> cuts os md i = false) ->
  continues extra svc L w md os a ge route c l s parent last P ->
  run_by route (OutsideStep:=E) FileCall.owned result ge lo (cuts os md)
    (fun _ z j t => exists next, lstep_with extra E svc ge lo (Some ev) z next /\ P next j t)
    c (cuts os md pc) l pc v.
Proof.
  intros pc root lf f s k inner entry links cs F D lo pm E lines last result Cut Trace Honest Control Laws
    Plan Ctx Framed Home Res State Saved Pos Child Prior Away Frames Source Context Early Reply Op
    Before Line Local Range Base Sig Tag Miss Slot Called Delivery Unique Here Inside [StartItem Continue].
  assert (At : cuts os md last = true).
  { destruct StartItem as (x & Item & Start). exact (SelectWindows.cut_member os md x last Item (or_introl Start)). }
  assert (Prefix : reaches route c pc v).
  { destruct (OpaqueRoute.transfer a u _ _ _ _ Range Base Slot) as (op & _ & _ & Step).
    unfold OpaqueRoute.call_line in Step. apply Z.eqb_neq in Miss. rewrite Miss in Step.
    refine (reach_step route c callpc u _ _ _ (fun _ => false) pc v Before Line Local _).
    rewrite Step. unfold helper_result. now rewrite Called. }
  pose proof Cut as [Ready _ _ Path Replay Back _ _ Program LocalState _].
  destruct (ServiceCopy.invocation _ _ _ _ _ _ _ _ Early Reply) as (Point & Invoke & Mem).
  pose proof (proj1 (SelectTyped.fixed_inputs w md c (proj1 Program) Ready)) as Start.
  assert (Member : In (IFunc f) md).
  { destruct (ServiceReach.live_member extra svc L md ge c l Program Start
      (ServiceTyped.linked_reach _ _ _ _ _ _ _ Path)) as (d & Link & _). unfold f,lf. inversion Link; assumption. }
  assert (Keep : SelectLibraryLocals.scoped cs (lc_mem l) (after ev)).
  { destruct Reply as (_ & _ & _ & Bound & _). rewrite Mem in Bound.
    pose proof (PrivateHeap.effect_arguments _ _ _ _ _ _ _ (Bound s eq_refl)) as Safe.
    exact (SelectLibraryLocals.scope_rows _ (SelectFootprint.plain (fun _ => False)) _ _ (fun _ _ h => h)
      (fun d H => SelectLibraryLocals.outside_rows _ _ _ _ _ _ _ (Source d H) (conj (proj1 Replay) (proj1 (proj2 Replay))) Safe)). }
  assert (OldKeep : SelectLibraryLocals.scoped (lc_callers l) (lc_mem l) (after ev)).
  { intros d n (j & fr & pd & y & z & Found & Rest). apply Keep. now exists (S j),fr,pd,y,z. }
  assert (Paid : History.paid w (lc_mem l) (after ev)).
  { destruct Op as [Same|[p Free]]; [now apply History.same|exact (proj1 (ServiceFree.receipt w E _ _ _ Free))]. }
  assert (Stacks : forall d endp, object_region d (m_regions (lc_mem l)) = Some (mkRegion d endp Stack Live) ->
      object_region d (m_regions (after ev)) = Some (mkRegion d endp Stack Live)).
  { intros d endp Found. destruct Op as [->|[p Free]]; [exact Found|].
    destruct p; try discriminate; [injection Free as _ Eq; now rewrite <- Eq|]. destruct (SelectFreeHeap.region_after _ _ _ _ _ Free Found) as [Same|[Bad _]]; [exact Same|discriminate]. }
  destruct (OutsideRestore.restore_with_room w md os a c l s b (actual ev) (answer ev) (after ev) parent before pl rc ls K ro arrays k entry (symbol_name b) v
    Ready Plan Ctx Framed State Back Saved Pos Child Prior Away Frames Invoke LocalState
    (fun _ => Keep) (fun H _ => FastRoom.pending c w _ _ Paid (proj1 (Laws H)) (proj2 (Laws H))) OldKeep Context Delivery Stacks)
    as (Current & Map & Old & K' & ro' & arrays' & Waiting & Saved' & Restored & World & Scan & Lock & Space & Clear & body & Words).
  let post := constr:(fun (_ : function_call) z j t => reaches route c j t -> exists next,
      lstep_with extra E svc ge lo (Some ev) z next /\ P next j t) in
  assert (Run : run_by route (OutsideStep:=E) FileCall.owned result ge lo (cuts os md) post c (cuts os md pc) l pc v).
  { refine (IndirectResume.resume_copy w md os a ge route c l s (answer ev) (after ev) v entry parent pl rc ls K' ro' arrays' dst inner body pc exc retok finish
      _ Program Ready Member Control Restored Plan Ctx Framed Home Res (Current (fun _ => false))
      Map Old Waiting Saved' World (linked_origins _ _ Honest) Scan Lock (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Child))) Clear Words Unique Here Inside _).
    intros z cap out next _ Result Copy.
    pose proof (ServiceCopy.copy extra svc E md ge l ir ev e v z cap out Early Reply Result Copy) as Move.
    destruct (ServiceCopy.saved extra svc _ E md ge c l ev out Program Start Path Point Move) as [Vacant Read].
    split; [exact Vacant|]. split; [exact Read|]. intros t Frame Mapped Active [Roots Live].
    exists l. split; [apply rt_refl|]. fold lines last. rewrite At. apply as_tree, SelectRun.leaf. intro Reached.
    exists next. split; [exact Move|].
    assert (Phase : phase w md os a c next last t) by (apply running; [exact Frame|now exists parent|exact StartItem]).
    destruct (ServiceConsumer.post_copy extra svc L w md os a ge [] c l oldpc before next ev route last t
      Cut Trace Move Op Mapped Phase Roots Live) as [Inv History].
    exact (Continue ev out t eq_refl Move Inv History Frame Active Reached). }
  pose proof (reached_by route _ _ _ _ _ _ _ _ _ _ _ Run Prefix) as Tree.
  apply as_tree in Tree. apply as_tree.
  refine (SelectRun.carry_path a E E _ _ _ _ _ _ _ _ _ _ l _ _ _ _
    (fun _ _ _ _ _ h => h) _ (fun _ _ _ _ _ h => h) Tree (rt_refl _ _ _)).
  intros z j t _ [End Reach]. exact (End Reach).
Qed.
