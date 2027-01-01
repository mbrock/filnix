(** A failed tag comparison sends the caller through the generic entry. The caller builds a packet before
    it transfers control to the adapter. *)

From Backend Require ColdRequest PointerMode Rows PointerEdge.
From Stdlib Require Import String List ZArith Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Semantics ExternalMachine.
From Backend Require Import SelectTerms Plan Layout Regs Amd64Word Amd64Memory Amd64ProcedureLoop Amd64File
  Amd64Labels Amd64LoopGuard Amd64AuditCompiler Amd64StaticUsesLines Located Gimso SelectRep SelectCall
  SelectDriver SelectRuntime SelectInv SelectRetained SelectAdapterFrame OpenLocated OpenReplay
  SelectImportResult SelectIndirectLink SelectImportLane SelectRouting SelectCrossEdge FunctionImage
  ImageViews Text.
From Backend Require SelectSuspended SelectMixed BufferedOrigin Lift ExitHistory DirectManifest NextChoice
  JointFamilies JointInvariant LibraryOffer PointerCut Amd64Compiled SelectDynamicForm PacketFixed
  PacketSetup SelectGenericSetup SelectIndirectRun SelectIndirectWords SelectDynamicWindow
  SelectExternal SelectWindows SendCut.
From Backend Require PacketAdmit PacketProtect PacketFastBack FixedSender BufferedBase BufferedPush BufferEntry Ledger SelectProjection SelectContext.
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
Variable evidence : @SendCut.evidence count.
Hypothesis Reports : PointerEdge.reports (extra:=extra) (loader:=loader) raw locate relocate V providers evidence.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Variable i : id.
Variable D : footprint.
Let w := active_world V i D.
Let ptr := JointFamilies.ptr arms.
Context {how : BufferedOrigin.binding}.
Let pol := policy_of (PointerMode.mode (loader:=loader) (extra:=extra) raw V providers ptr locate units relocate root first evidence Linked Services i D how).
Let A := files i.
Let ge := env A.
Let md := program A.
Let lo := layout_of md.
Local Open Scope string_scope.
Local Open Scope list_scope.
Theorem run os (a : addresses (rt A) (output_lines os)) (route:routing a) c priv l call j base sig x aux fast ret
    ord eb pos op idx out p0 size cells need results
    parent u pl xs zs :
  let outer := call_machine c in let lf := lc_frame l in let f := lf_fn lf in
  let pm := lo_place lo f in let args := site_args call in let n := site_name call in
  let code := output_lines os in let rc := SelectDriver.context x in
  let slow := SelectDynamicForm.slow_lines rc (eb_label eb) idx args out in
  let dst := (SelectDriver.start os x + List.length fast + List.length ret + 2)%nat in
  let resume := resume_frame_at call lf (lf_store lf) in
  let R := fun lw cap => forall K ro, active_demands w md c l u K ro -> home_lower w K (lc_mem l) ro u lw cap in
  A = File md code (rt A) a ge (table A) ->
  policy_of route = pol ->
  JointInvariant.entry_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first i D c how ->
  PointerCut.cut (extra:=extra) raw V providers i D how c l call xs ->
  (is_free_name (site_name call) = false -> PointerEdge.sent (extra:=extra) (loader:=loader) raw V providers i how c call xs (lc_mem l)) -> Ledger.account w (call_memory c) (lc_mem l) -> open_reached E md ge c l ->
  (local_objects f <> [] -> 2^47 <= fst (local_space w) /\ stable w) ->
  FixedSender.ready w md c how -> BufferedBase.anchor w md os a how c priv u ->
  program_ok md ge -> BufferedBase.setup w md c priv -> honest w (rt A) -> open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  returns_outside a c /\ BufferedBase.support w md os a route c -> (exists start, label_pc code (call_label c) = Some start) ->
  active_frame w md os a priv parent l u -> FixedSender.backed c u -> resident w md c l u -> frame_ready l ->
  SelectLocalState.live w md c l u -> In (IFunc f) md -> SelectSuspended.call_suffix resume ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> SelectRep.depth rc mod 16 = 0 -> dynamic_home pm rc out ->
  SelectDriver.action x = Instruction ord eb pos op ->
  SelectDynamicForm.decode op = Some (idx,out,p0,sig,args,size,cells,need,results) ->
  site_result call = binding_of (SelectDriver.context x) out ->
  function_lower w n = Some base -> i <> j -> DirectManifest.owner providers n = Some j ->
  find_fn ge n = None -> word_at u (base+16) <> sig ->
  Amd64Compiled.force_pieces (module_code_allocated md) = Some os -> In x (items md) -> ptr i os x = true ->
  emitted x = fast ++ ret ++ slow -> forallb (SelectDriver.uninterrupted SelectExternal.runtime_name) slow = true ->
  placed_at code (SelectDriver.start os x) (emitted x) -> unique_labels code = true ->
  SelectMixed.mixed rc parent u (view pm (lf_store lf)) R args xs zs ->
  slot (rc_cx rc) KAux = Some aux -> 8 <= aux <= SelectRep.depth rc -> contents parent u aux = base ->
  SelectIndirectWords.supported args -> (List.length args <= 32)%nat ->
  channel_exit md os resume (lc_callers l) (SelectWindows.finish os x) ->
  run_by route (OutsideStep:=E) BufferEntry.owned (BufferedBase.checked E w ge) ge lo (cuts os md)
    (BufferedBase.either w md os a how E ge route c) c false l dst u.
Proof.
  intros outer lf f pm args n code rc slow dst resume R Listing Policy Called Cut OriginSent Trace Actual Laws Facts Anchor Program Ready Honest Reach Replay Outside Origin
    State Back Roots Control LocalState Member Suffix Plan Ctx Framed Depth Home Act Dec Res Pin Diff Owner Absent Miss
    Built Item On Code Free Placed Unique Given Slot Range Word Types Len Exit.
  destruct (SelectDynamicWindow.slow_window os md x fast ret (eb_label eb) idx args out Built Unique Item Code Free Placed)
    as (_ & Setup & Tail & Bound & End & Open).
  set (setup := SelectGenericSetup.setup rc args) in *. set (pc := (dst + List.length setup)%nat) in *.
  set (off := (List.length fast + List.length ret + 2 + List.length setup)%nat).
  assert (Eq : pc = (SelectDriver.start os x + off)%nat) by (unfold pc,dst,off; lia).
  assert (At : nth_error (emitted x) off = Some generic_line).
  { rewrite Code. unfold slow,SelectDynamicForm.slow_lines,off. rewrite nth_error_app2 by lia. rewrite nth_error_app2 by lia.
    replace (List.length fast + List.length ret + 2 + List.length setup - List.length fast - List.length ret)%nat with (S (S (List.length setup))) by lia.
    cbn [app nth_error]. fold setup. rewrite nth_error_app2 by apply Nat.le_refl. now rewrite Nat.sub_diag. }
  assert (Different : forall tag addr, fast_object w n = Some (tag,addr) -> tag <> sig).
  { intros tag addr Obj. destruct (linked_fast _ _ Honest _ _ _ Obj) as (b & generic & Lower & _ & _ & Read).
    rewrite Pin in Lower. injection Lower as <-. pose proof Roots as (K & ro & arrays & Heap & _).
    destruct (Read _ _ (history_at _ _ _ _ _ _ _ _ Heap)) as (_ & _ & _ & Old & _). now rewrite <- Old. }
  assert (Small : wrap S64 base = base) by (rewrite <- Word; unfold contents; apply wrap_small,read_at_range).
  fold rc dst setup pc in Setup,Tail,Bound,End,Open. rewrite End in Exit,Open.
  refine (PacketSetup.setup_segment_by w md os a ge route c priv parent u l dst pl rc aux base _ R args xs zs _
    Ready Anchor Back Roots State Plan Ctx Framed Slot Range Word Small (SelectIndirectRun.saved_packet _ _ _ _ _ _ _ _ Types Given)
    Len Setup _ _).
  - intros h H. apply Open. unfold pc,setup in *. lia.
  - intros v (Map & Thread & Base & Count & Bytes & Regs) Packet _ Hist Line.
    refine (PacketFixed.run raw locate units relocate V providers library provide marks root first Gates Checks evidence Reports Linked Services i D os a route c priv l call j base sig pc v x off
      ord eb pos op idx out p0 size cells need results parent u pl rc out xs zs (special_label (rc_cx rc) "exc")
      (local_label (rc_cx rc) (eb_label eb) (decimal idx) "retok") (local_label (rc_cx rc) (eb_label eb) (decimal idx) "done")
      Listing Policy Called Cut OriginSent Trace Actual Laws Facts Anchor Program Ready Honest Reach Replay Outside Origin State Back Roots Control LocalState Member Suffix Plan Ctx
      Framed Depth Home Res Act Dec Res Pin Diff Owner Absent Different Built Item On Eq At Given Base Hist Map _ Thread Bytes _ _ Bound Line Unique Len Count Packet Tail _ Exit).
    + apply Regs. now left.
    + apply Regs. right. now left.
    + intros r [<-|[<-|[<-|[<-|[<-|[]]]]]]; apply Regs; cbn; auto 8.
    + intros h H. apply Open. split; [unfold pc in *; lia|exact (proj2 H)].
Qed.
End Run.
