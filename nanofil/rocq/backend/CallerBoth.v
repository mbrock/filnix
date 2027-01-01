(** A call into another file can use either entry of the same function. The caller compares the tag before
    choosing how to pass its arguments. *)

From Backend Require ColdRequest PointerMode Rows PointerEdge.
From Stdlib Require Import String List ZArith Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Semantics ExternalMachine.
From Backend Require PointerRuntime.
From Backend Require Import SelectTerms Plan Layout Regs Amd64Word Amd64Machine Amd64Step
  Amd64ProcedureLoop Amd64File Amd64Labels Amd64LoopGuard Amd64AuditCompiler Amd64StaticUsesLines Located
  Gimso SelectRep SelectCall SelectDriver SelectRuntime SelectInv SelectRetained SelectMoves SelectFragment
  SelectAdapterFrame OpenLocated OpenReplay SelectImport SelectImportResult SelectImportLane SelectRouting
  SelectCrossEdge FunctionImage ImageViews SelectReturn SelectAccessStep SelectAuxSlot SelectFastCall
  SelectTrack.
From Backend Require SelectSuspended BufferedOrigin Lift ExitHistory DirectManifest NextChoice
  JointFamilies JointInvariant LibraryOffer PointerCut Amd64Compiled SelectDynamicForm SelectDynamicWindow
  SelectExternal SelectWindows CallerFast CallerTag CallerSetup CallerInputs SelectFastPrefix
  SelectFastWindow SelectIndirectSetup SelectRoutes CallerMatch FastEvent.
From Backend Require SendCut PacketFixed PacketBoth PacketPrefix Indirect SelectFamilies.
Import ListNotations.
Local Open Scope Z_scope.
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
Let E := Rows.effect loader extra L.
Hypothesis Gates : SendCut.named_with (loader:=loader) (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first.
Hypothesis Checks : PacketFixed.checks_with (snapshot:=loader) (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks root first.
Hypothesis Runtime : PointerRuntime.reached_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first.
Variable evidence : @SendCut.evidence count.
Hypothesis Reports : PointerEdge.reports (extra:=extra) (loader:=loader) raw locate relocate V providers evidence.
Hypothesis OrdinaryExit : SendCut.ordinary_by raw V providers E evidence.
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
Local Open Scope string_scope.
Local Open Scope list_scope.
Theorem run {result:FileCall.exit_contract} (LocalExit:SelectCall.local_exit result) os (a : addresses (rt A) (output_lines os)) (route:routing a) c l call j base sig x aux ret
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
  PointerCut.cut (extra:=extra) raw V providers i D BufferedOrigin.ordinary c l call xs ->
  (is_free_name (site_name call) = false -> PointerEdge.sent (extra:=extra) (loader:=loader) raw V providers i BufferedOrigin.ordinary c call xs (lc_mem l)) -> ExitHistory.trace w (LinkedIR.E_link_roots extra L) (call_memory c) (lc_mem l) ->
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
  function_lower w n = Some base -> i <> j -> DirectManifest.owner providers n = Some j ->
  f = fn x ->
  Amd64Compiled.force_pieces (module_code_allocated md) = Some os -> In x (items md) -> ptr i os x = true ->
  SelectFamilies.fam_dynamic_for true md x = true ->
  emitted x = fast ++ ret ++ slow -> forallb (SelectDriver.uninterrupted SelectExternal.runtime_name) slow = true ->
  placed_at code (SelectDriver.start os x) (emitted x) -> unique_labels code = true ->
  (forall h, (start < h < hit + List.length send)%nat -> cuts os md h = false) ->
  slot (rc_cx rc) KAux = Some aux -> aux_slot rc pm aux = true ->
  SelectRouting.reaches route c start initial ->
  channel_exit md os resume (lc_callers l) (SelectWindows.finish os x) ->
  resume_suffix md os (hit + List.length send)%nat ->
  (forall st m, let next := resume_at l call m st in channel_window md os (lc_frame next) (lc_callers next) rc (channels_of out) (SelectReservation.reservation (Abi.fast_args args)) (hit + List.length send)%nat /\
    exists y, SelectDriver.site os md y next (hit + List.length send)%nat) ->
  open_reached E md ge c before ->
  run_by route (OutsideStep:=E) FileCall.owned result ge lo (cuts os md)
    (rep os md (fun d last h v =>
      tracking E md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_by w md os a ge true route)) d last h v \/
      ptr i os x = true /\ exists dest,
        tracking E md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_at_by w md os a ge true route [dest])) d last h v)) c false before start initial.
Proof.
  intros outer lf f pm args n code rc guard send fast slow start hit dst resume R run Listing Policy Called Cut OriginSent Trace Laws Program Ready Reach Replay Outside Origin
    State Back Roots Control LocalState Member Suffix Path Steps Mem CS Fn Locals First Last Ghost Pending Pair Plan Ctx Framed Depth Home Act Dec Res Pin Diff Owner Current
    Built Item On Family Code Free Placed Unique Inside Slot Aux Machine Exit Suf Window ActualPath.
  enough (Run : run before start initial).
  { eapply settle_by; [|exact (track_by a route ge (fun _ => True) _ _ _ _ _ _ result result (fun _ _ _ _ _ h => h) Run I ActualPath)].
    intros last h v _ [Point [[History Result] PathEnd]]. exists last. split; [apply rt_refl|]. split; [exact Point|]. destruct Result as [Normal|[d PendingResult]].
    - left. exact (conj (conj History Normal) PathEnd).
    - right. split; [exact On|]. exists d. exact (conj (conj History PendingResult) PathEnd). }
  pose proof Called as (_ & _ & _ & Honest & _).
  pose proof Cut as (_ & Site & Args & _). pose proof Site as (_ & _ & _ & _ & _ & _ & _ & Absent).
  destruct (CallerInputs.dynamic raw V providers i D os a x ord eb pos op idx out p0 sig size cells need results call c l parent xs
    Family Act Dec Item Current Program Ready Reach Site Args) as (Fits & Types & Len & Mixed).
  destruct (PacketBoth.selection raw locate units relocate V providers library provide marks root first Gates Checks i D os x ord eb pos op idx out p0 sig size cells need results call j base Built Item On Act Dec Res Pin Diff Owner Absent)
    as (Checked & Room & tag & entry & Selected & Match).
  assert (Row : fast_object w n = Some (tag,entry) \/ (tag = 0 /\ fast_object w n = None /\
    exists generic, generic_header w base generic)) by (unfold PacketBoth.selected in Selected; tauto).
  destruct (linked_functions _ _ Honest _ _ Pin) as [Link Header].
  pose proof Roots as (K & ro & ar & Heap & _). specialize (Header _ _ (history_at _ _ _ _ _ _ _ _ Heap)).
  destruct (SelectDynamicWindow.slow_window os md x fast ret (eb_label eb) idx args out Built Unique Item Code Free Placed)
    as (Generic & _ & _ & _ & End & Open).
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
    Valid Plain Reads Env Honest Ready Path State Back Roots Steps Mem CS (eq_sym Fn) Locals First Last Ghost Plan0 Ctx0 _ _ Slot LocalState Pending Pair Header Link Pin Row _ Guard _ Machine _).
  - rewrite Fn. exact Body.
  - rewrite Fn. exact Aux.
  - intros _. split; [exact Fits|]. split; [exact Generic|]. apply Open. fold dst. lia.
  - intros h H. apply Inside. unfold hit,guard in *. lia.
  - intros u Reached At Back' Live Cells Word. destruct (Mixed u At) as [zs Given].
    pose proof (slot_range _ _ _ _ (proj1 (aux_slot_ok _ _ _ _ _ Aux (area _ _ _ _ _ _ _ _ At _ _ Plan Ctx)))) as Range.
    destruct (Z.eqb_spec tag sig) as [Same|Mismatch].
    + destruct (Match Same) as (q & b & Loc & Away & Table & Find & Route & Symbol & Addr & Good). subst tag.
      pose proof (PacketBoth.hit_object _ _ _ _ Selected) as Obj.
      destruct (linked_fast w _ Honest n sig entry Obj) as (b0 & generic & Lower & _ & _ & Read).
      rewrite Pin in Lower. injection Lower as <-.
      refine (CallerFast.fast_segment LocalExit w md os a ge route c parent u l hit pl rc aux base _ (R u) args xs zs _ Ready Back' Live At Plan Ctx Framed Slot Range Word Given _ Send _ Reached _).
      * exact Room.
      * intros h H. apply Inside. unfold hit,send in *. lia.
      * intros pc v t EndPC Prefix Hist (_ & Map & BP & Regs) SP Bytes _ Packet Line Quiet.
        destruct (Read _ _ Hist) as (Access & Target & _ & Tag & _).
        assert (Base : get_reg S64 RSI t = base).
        { unfold t,prepare_fast. rewrite get_set_reg_same by easy. apply wrap_small. pose proof (proj1 Header). change (0 <= base < 2^64). lia. }
        fold send in EndPC. rewrite <- EndPC in Window,Suf.
        assert (Test : FastEvent.result_guard code pc args).
        { pose proof (proj1 (proj1 (Window (lf_store lf) (lc_mem l)))) as Here.
          intros h op' AtOp. apply Here. unfold SelectReservation.release in AtOp |- *.
          destruct (_ >? _) in AtOp |- *; destruct h as [|[|[|h]]]; try discriminate;
            destruct (channels_of out); exact AtOp. }
        assert (Bound : (S pc < List.length code)%nat).
        { apply nth_error_Some. specialize (Test 0%nat). rewrite Nat.add_0_r in Test.
          unfold SelectReservation.release in Test. destruct (_ >? _) in Test;
            specialize (Test _ eq_refl); congruence. }
        set (off := (pc-start)%nat).
        assert (Eq : pc = (SelectDriver.start os x + off)%nat) by (fold start; unfold off,hit in *; lia).
        assert (Offset : (off < List.length (emitted x))%nat).
        { rewrite Code,!length_app. unfold fast. rewrite length_app. unfold off,hit in *. lia. }
        assert (Here : nth_error (emitted x) off = Some fast_line).
        { apply nth_error_Some in Offset. destruct (nth_error (emitted x) off) as [y|] eqn:AtY; [|congruence].
          pose proof (Placed _ _ AtY) as AtCode. rewrite <- Eq in AtCode. exact (eq_trans (eq_sym AtCode) Line). }
        rewrite Addr in Obj,Target. pose proof Target as Actual. rewrite <- Addr in Target.
        eapply settle_by; [|refine (CallerMatch.run raw locate units relocate V providers library provide marks root first Gates Runtime evidence OrdinaryExit Linked Services i D os a route c l call j base sig pc t x off
          ord eb pos op idx out p0 size cells need results parent u pl rc out xs zs q b Listing Policy Called Cut OriginSent Trace Laws (conj Valid (conj Plain (conj Reads Env)))
          Ready Honest Reach Replay Outside Origin At Back' Live Control Cells Member Suffix Plan Ctx Framed Depth Home Res Act Dec Res Pin Diff Owner Tag Built Item On Checked Eq Here
          Given Base Hist Map SP _ Bytes BP _ Bound Line (Packet _) Obj Actual _ Table Find Route Symbol Good Test Suf Window)].
        -- intros last h y _ [Y [H Inv]]. exists last. split; [apply rt_refl|]. split; [exact Y|]. split; [exact H|].
           destruct out as [[d|d]|r d|e g]; try (left; exact Inv). right. now exists d.
        -- change (get_reg S64 RDI (set_reg S64 RDI (tls parent) v) = tls parent). rewrite get_set_reg_same by easy. apply wrap_wrap.
        -- intros r _. destruct r; apply Regs.
        -- fold files. unfold foreign,FunctionImage.destination,FunctionImage.lookup.
           assert (Decode : file_decode (SelectCrossEdge.code (files i)) fast_line = Some (Extra (Indirect (mkAddress RSI 0)))) by reflexivity.
           rewrite Decode.
           assert (EA : effective_address (mkAddress RSI 0) t = base).
           { unfold effective_address. cbn [address_base address_displacement]. rewrite Z.add_0_r,<- Base. apply wrap_small,get_reg_range. }
           unfold files. rewrite EA,Access,Target,Away,Loc. destruct (Fin.eq_dec i j); congruence.
    + pose proof Live as (K' & ro' & ar' & Kept & _).
      destruct (PacketPrefix.read_tag _ _ _ _ _ _ Honest Pin Row _ _ (history_at _ _ _ _ _ _ _ _ Kept)) as [_ Tag].
      eapply settle_by; [|exact (CallerSetup.run raw locate units relocate V providers library provide marks root first Gates Checks evidence Reports Linked Services i D LocalExit os a route c l call j base sig x aux fast ret
        ord eb pos op idx out p0 size cells need results parent u pl xs zs Listing Policy Called Cut OriginSent Trace Laws (conj Valid (conj Plain (conj Reads Env)))
        Ready Honest Reach Replay Outside Origin At Back' Live Control Cells Member Suffix Plan Ctx Framed Depth Home Act Dec Res Pin Diff Owner Absent
        ltac:(now rewrite Tag) Built Item On Code Free Placed Unique Given Slot Range Word Types Len Reached Exit)].
      intros last h v _ [Y [H Inv]]. exists last. exact (conj (rt_refl _ _ _) (conj Y (conj H (or_introl Inv)))).
Qed.
End Run.
