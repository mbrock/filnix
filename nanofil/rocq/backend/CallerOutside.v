(** The caller can reach a library function through a pointer even when the image supplies no definition.
    The checked library row identifies the adapter that takes the packet. *)

From Backend Require ColdRequest PointerMode Rows ColdOutsideInvoke.
From Stdlib Require Import String List ZArith Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Semantics ExternalMachine.
From Backend Require Import SelectTerms Plan Layout Regs Amd64Word Amd64Memory Amd64ProcedureLoop Amd64File
  Amd64Labels Amd64LoopGuard Amd64AuditCompiler Amd64StaticUsesLines Located Gimso SelectRep SelectCall
  SelectDriver SelectRuntime SelectInv SelectRetained SelectMoves SelectFragment SelectAdapterFrame OpenIR
  OpenLocated OpenReplay SelectImport SelectImportResult SelectImportLane SelectRouting SelectCrossEdge
  FunctionImage ImageViews Text SelectReturn SelectAccessStep SelectAuxSlot SelectTrack.
From Backend Require SelectSuspended BufferedOrigin Lift ExitHistory SelectRun DirectManifest NextChoice
  JointFamilies JointInvariant LibraryOffer PointerCut Amd64Compiled SelectDynamicForm SelectGenericCaller
  SelectGenericSetup SelectIndirectRun SelectDynamicWindow SelectExternal SelectWindows CallerInputs
  SelectFastPrefix SelectFastWindow SelectIndirectSetup SelectRoutes OutsideRow OutsideFixed ColdOutsideFixed.
From Backend Require SendCut SelectFamilies ServiceBoundary ServiceOld OpaqueService.
Import ListNotations.
Local Open Scope Z_scope.

(** With unnamed services disabled, the service log must be empty.
    We can therefore enter the service proof with a linked history
    and recover a linked history when the named call returns. *)
Lemma history w (E F : OpenIR.effect) m t :
  (forall ge s xs u o v, E ge s xs u o v -> F ge s xs u o v) ->
  ExitHistory.trace w E m t -> ExitHistory.trace w F m t.
Proof.
  intros Move Trace. induction Trace.
  - constructor.
  - eapply ExitHistory.same; eassumption.
  - eapply ExitHistory.local; eassumption.
  - eapply ExitHistory.grant; eassumption.
  - eapply ExitHistory.freed; eassumption.
  - eapply ExitHistory.popped; eassumption.
  - destruct H as [Run Bound]. eapply ExitHistory.returned; [exact IHTrace| |eassumption].
    split; [apply Move; exact Run|exact Bound].
  - eapply ExitHistory.copied; eassumption.
Qed.

Lemma silent extra L ge s xs m o t : ServiceBoundary.effect extra OpaqueService.disabled L ge s xs m o t ->
  LinkedIR.E_link_roots extra L ge s xs m o t.
Proof. intros [log H]. now apply ServiceOld.old_link in H as [_ H]. Qed.

Section Run.
Context {extra : list Values.ptr}.
Context {loader : option ColdRequest.snapshot}.
Context {count:nat} {arms:JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Context (raw:id -> file) (locate:Z -> option (id * nat)) (units:id -> nat) (relocate:id -> string -> option Z)
  (V : @views count) (providers:list (name * id)) (library:id -> LibraryOffer.manifest) (provide:id -> name -> bool)
  (marks:id -> bool) (root:id) (first:function_call).
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Hypothesis Gates : SendCut.named_with (loader:=loader) (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first.
Variable evidence : @SendCut.evidence count.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Variable i : id.
Variable D : footprint.
Let w := active_world V i D.
Let ptr := JointFamilies.ptr arms.
Let pol := policy_of (PointerMode.mode (loader:=loader) (extra:=extra) raw V providers ptr locate units relocate root first evidence Linked Services i D BufferedOrigin.ordinary).
Let A := files i.
Let ge := env A.
Let md := program A.
Let lo := layout_of md.
Let E := Rows.effect loader extra L.
Local Open Scope string_scope.
Local Open Scope list_scope.
Theorem run {result:FileCall.exit_contract} (LocalExit:SelectCall.local_exit result) os (a : addresses (rt A) (output_lines os)) (route:routing a) c l call g generic key base sig x aux ret
    ord eb pos op idx out p0 size cells need results
    parent before initial pl xs :
  let outer := call_machine c in let lf := lc_frame l in let f := lf_fn lf in
  let pm := lo_place lo f in let args := site_args call in let n := site_name call in
  let code := output_lines os in let rc := SelectDriver.context x in
  let guard := SelectFastWindow.prefix rc (eb_label eb) idx p0 sig in
  let send := SelectIndirectSetup.fast_send rc (Abi.fast_args args) in let fast := guard ++ send in
  let slow := SelectDynamicForm.slow_lines rc (eb_label eb) idx args out in
  let start := SelectDriver.start os x in let hit := (start + List.length guard)%nat in
  let dst := (SelectDriver.start os x + List.length fast + List.length ret + 2)%nat in
  let resume := resume_frame_at call lf (lf_store lf) in
  let R := fun u lw cap => forall K ro, active_demands w md c l u K ro -> home_lower w K (lc_mem l) ro u lw cap in
  let run := run_by route (OutsideStep:=E) FileCall.owned result ge lo (cuts os md)
    (rep os md (Lift.recorded (extra:=extra) w L (fun d last j v => inv_by w md os a ge true route d last j v \/ exists dest, inv_at_by w md os a ge true route [dest] d last j v))) c false in
  A = File md code (rt A) a ge (table A) ->
  policy_of route = pol ->
  JointInvariant.entry_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first i D c BufferedOrigin.ordinary ->
  PointerCut.cut (extra:=extra) raw V providers i D BufferedOrigin.ordinary c l call xs -> ExitHistory.trace w (LinkedIR.E_link_roots extra L) (call_memory c) (lc_mem l) ->
  (local_objects f <> [] -> 2^47 <= fst (local_space w) /\ stable w) ->
  program_ok md ge -> ready w md c -> open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  returns_outside a c /\ services route w md c -> (exists start, label_pc code (call_label c) = Some start) ->
  active_frame w md os a c parent before initial -> backed c initial -> resident w md c before initial -> frame_ready l ->
  SelectLocalState.live w md c before initial -> In (IFunc f) md -> SelectSuspended.call_suffix resume ->
  open_reached LinkedIR.E_boundary md ge c before -> SelectLiveness.local_path ge lo [] before l ->
  lc_mem l = lc_mem before -> lc_callers l = lc_callers before -> lf_fn (lc_frame before) = f ->
  lf_locals lf = lf_locals (lc_frame before) -> (forall b, lf_at (lc_frame before) <> Enter b None) ->
  (forall b, lf_at lf <> Enter b None) -> only_ghosts (lf_store (lc_frame before)) (lf_store lf) ->
  pending_locals l = pending_locals before -> pair_input rc parent initial (Tmp p0) base base ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> SelectRep.depth rc mod 16 = 0 -> dynamic_home pm rc out ->
  SelectDriver.action x = Instruction ord eb pos op ->
  SelectDynamicForm.decode op = Some (idx,out,p0,sig,args,size,cells,need,results) ->
  site_result call = binding_of (SelectDriver.context x) out ->
  function_lower w n = Some base -> L ge n = None ->
  OutsideRow.row (E_roots extra) files locate i w (JointFamilies.abort arms) n base g generic key OutsideRow.Adapter (OutsideRow.object_tag w n) (site_result call) args ->
  (match loader with None => True | Some _ => ColdOutsideInvoke.success (extra:=extra) files i w n base g generic key (site_result call) args end) ->
  OutsideRow.object_tag w n <> sig ->
  f = fn x ->
  Amd64Compiled.force_pieces (module_code_allocated md) = Some os -> In x (items md) -> ptr i os x = true ->
  SelectFamilies.fam_dynamic_for true md x = true ->
  emitted x = fast ++ ret ++ slow -> forallb (SelectDriver.uninterrupted SelectExternal.runtime_name) slow = true ->
  placed_at code (SelectDriver.start os x) (emitted x) -> unique_labels code = true ->
  (forall h, (start < h < hit + List.length send)%nat -> cuts os md h = false) ->
  slot (rc_cx rc) KAux = Some aux -> aux_slot rc pm aux = true ->
  SelectRouting.reaches route c start initial ->
  channel_exit md os resume (lc_callers l) (SelectWindows.finish os x) ->
  open_reached E md ge c before ->
  run_by route (OutsideStep:=E) FileCall.owned result ge lo (cuts os md)
    (rep os md (fun d last h v =>
      tracking E md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_by w md os a ge true route)) d last h v \/
      ptr i os x = true /\ exists dest,
        tracking E md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_at_by w md os a ge true route [dest])) d last h v)) c false before start initial.
Proof.
  intros outer lf f pm args n code rc guard send fast slow start hit dst resume R run Listing Policy Called Cut Trace Laws Program Ready Reach Replay Outside Origin
    State Back Roots Control LocalState Member Suffix Path Steps Mem CS Fn Locals First Last Ghost Pending Pair Plan Ctx Framed Depth Home Act Dec Res Pin AbsentLink Row Strong Miss Current
    Built Item On Family Code Free Placed Unique Inside Slot Aux Machine Exit ActualPath.
  enough (Run : run before start initial).
  { eapply settle_by; [|exact (track_by a route ge (fun _ => True) _ _ _ _ _ _ result result (fun _ _ _ _ _ h => h) Run I ActualPath)].
    intros last h v _ [Point [[History Result] PathEnd]]. exists last. split; [apply rt_refl|]. split; [exact Point|]. destruct Result as [Normal|[d PendingResult]].
    - left. exact (conj (conj History Normal) PathEnd).
    - right. split; [exact On|]. exists d. exact (conj (conj History PendingResult) PathEnd). }
  pose proof Called as (_ & _ & _ & Honest & _).
  pose proof Cut as (_ & Site & Args & _). pose proof Site as (_ & _ & _ & _ & _ & _ & _ & Absent).
  destruct (CallerInputs.dynamic raw V providers i D os a x ord eb pos op idx out p0 sig size cells need results call c l parent xs
    Family Act Dec Item Current Program Ready Reach Site Args) as (Fits & Types & Len & Mixed).
  set (tag := OutsideRow.object_tag w n) in *.
  assert (Object : exists entry, fast_object w n = Some (tag,entry) \/ (tag = 0 /\ fast_object w n = None /\ exists gen, generic_header w base gen)).
  { pose proof Row as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Header).
    unfold tag,OutsideRow.object_tag in *. destruct (fast_object w n) as [[actual entry]|].
    - exists entry. now left.
    - exists 0. right. split; [reflexivity|]. split; [reflexivity|]. exists generic. exact (proj1 (proj2 Header)). }
  destruct Object as [entry Obj].
  destruct (linked_functions _ _ Honest _ _ Pin) as [Link Header].
  pose proof Roots as (K & ro & ar & Heap & _). specialize (Header _ _ (history_at _ _ _ _ _ _ _ _ Heap)).
  destruct (SelectDynamicWindow.slow_window os md x fast ret (eb_label eb) idx args out Built Unique Item Code Free Placed)
    as (Generic & Setup & Tail & Bound & End & Open).
  rewrite End in Open. fold rc in Generic,Open. fold dst in Generic,Open.
  pose proof Placed as Whole. rewrite Code in Whole.
  destruct (SelectRoutes.placed_split _ _ _ _ (proj1 (SelectRoutes.placed_split _ _ _ _ Whole))) as [Guard Send].
  destruct (here _ _ _ _ _ _ _ _ State) as (pl' & rc' & P & C & Body).
  rewrite Fn,Plan in P. injection P as <-. rewrite Fn,Ctx in C. injection C as <-. rewrite Fn in Body.
  destruct Program as (Valid & Plain & Reads & Env).
  assert (Positive : (0 < List.length send)%nat).
  { unfold send,SelectIndirectSetup.fast_send,EmitInst.entry_call. rewrite !length_app. cbn [List.length]. lia. }
  assert (Plan0 : Abi.lower_function (Abi.module_symbols md) (lf_fn (lc_frame before)) = Some pl) by now rewrite Fn.
  assert (Ctx0 : allocated_context (Abi.module_symbols md) (lf_fn (lc_frame before)) pl = Some rc) by now rewrite Fn.
  refine (SelectFastPrefix.fast_prefix LocalExit w md os a ge route c parent before l initial pl rc aux p0 n base sig tag entry dst start (eb_label eb) idx _
    Valid Plain Reads Env Honest Ready Path State Back Roots Steps Mem CS (eq_sym Fn) Locals First Last Ghost Plan0 Ctx0 _ _ Slot LocalState Pending Pair Header Link Pin Obj _ Guard _ Machine _).
  - rewrite Fn. exact Body.
  - rewrite Fn. exact Aux.
  - intros _. split; [exact Fits|]. split; [exact Generic|]. apply Open. fold dst. lia.
  - intros h H. apply Inside. unfold hit,guard in *. lia.
  - intros u Reached At Back' Live Cells Word. destruct (Mixed u At) as [zs Given].
    rewrite (proj2 (Z.eqb_neq _ _) Miss) in Reached |- *.
    pose proof (slot_range _ _ _ _ (proj1 (aux_slot_ok _ _ _ _ _ Aux (area _ _ _ _ _ _ _ _ At _ _ Plan Ctx)))) as Range.
    assert (Small : wrap S64 base = base) by (rewrite <- Word; unfold contents; apply wrap_small,read_at_range).
    set (setup := SelectGenericSetup.setup rc args) in *. set (pc := (dst + List.length setup)%nat) in *.
    fold rc dst setup pc in Setup,Tail,Bound,End,Open. rewrite End in Exit.
    refine (SelectGenericCaller.setup_segment_by LocalExit w md os a ge route c parent u l dst pl rc aux base _ (R u) args xs zs _
      Ready Back' Live At Plan Ctx Framed Slot Range Word Small (SelectIndirectRun.saved_packet _ _ _ _ _ _ _ _ Types Given)
      Len Setup _ Reached _).
    + intros h H. apply Open. unfold pc,setup in *. lia.
    + intros v _ (Map & Thread & Base & Count & Bytes & Regs) Packet _ Hist Line.
      pose proof Gates as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Dealloc).
      pose proof Cut as (_ & _ & _ & Reserve & _).
      destruct loader.
      { eapply settle_by; [|refine (ColdOutsideFixed.run (extra:=extra) files locate i w (JointFamilies.abort arms) relocate L os a route c l call g generic key base tag pc v
        parent u pl rc out xs zs (special_label (rc_cx rc) "exc") (local_label (rc_cx rc) (eb_label eb) (decimal idx) "retok")
        (local_label (rc_cx rc) (eb_label eb) (decimal idx) "done") Listing (fun line t => f_equal (fun r => SelectRun.leaves r line t) Policy) Reserve Trace Laws
        (PointerCut.outside_named_with raw V providers i locate units relocate library provide marks root first D c _ l call xs Gates Called Cut)
        (conj Valid (conj Plain (conj Reads Env))) Ready Honest Reach Replay Outside Origin At Back' Live Control Cells Member Suffix Plan Ctx
        Framed Depth Home Res Site (Dealloc i) AbsentLink Row Strong Given Base Hist Map _ Thread Bytes _ _ Bound Line Unique Len Count Packet Tail _ Exit)].
      * intros last h y _ [Y [H Inv]]. exists last. exact (conj (rt_refl _ _ _) (conj Y (conj H (or_introl Inv)))).
      * apply Regs. now left.
      * apply Regs. right. now left.
      * intros r [<-|[<-|[<-|[<-|[<-|[]]]]]]; apply Regs; cbn; auto 8.
      * intros h H. apply Open. split; [unfold pc in *; lia|exact (proj2 H)]. }
      eapply settle_by; [|refine (OutsideFixed.run (extra:=extra) files locate i w (JointFamilies.abort arms) relocate L os a route c l call g generic key base tag pc v
        parent u pl rc out xs zs (special_label (rc_cx rc) "exc") (local_label (rc_cx rc) (eb_label eb) (decimal idx) "retok")
        (local_label (rc_cx rc) (eb_label eb) (decimal idx) "done") Listing (fun line t => f_equal (fun r => SelectRun.leaves r line t) Policy) Reserve Trace Laws
        (PointerCut.outside_named_with raw V providers i locate units relocate library provide marks root first D c _ l call xs Gates Called Cut)
        (conj Valid (conj Plain (conj Reads Env))) Ready Honest Reach Replay Outside Origin At Back' Live Control Cells Member Suffix Plan Ctx
        Framed Depth Home Res Site (Dealloc i) AbsentLink Row Given Base Hist Map _ Thread Bytes _ _ Bound Line Unique Len Count Packet Tail _ Exit)].
      * intros last h y _ [Y [H Inv]]. exists last. exact (conj (rt_refl _ _ _) (conj Y (conj H (or_introl Inv)))).
      * apply Regs. now left.
      * apply Regs. right. now left.
      * intros r [<-|[<-|[<-|[<-|[<-|[]]]]]]; apply Regs; cbn; auto 8.
      * intros h H. apply Open. split; [unfold pc in *; lia|exact (proj2 H)].
Qed.
End Run.
