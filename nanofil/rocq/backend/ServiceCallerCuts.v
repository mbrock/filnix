(** A caller that has yet to invoke a service keeps its allocation
    history and its paid path together. Returning from a named call
    advances both. Copying the result advances neither. *)
From Stdlib Require Import List String Relations ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64File Amd64AuditCompiler
  Amd64Compiled Amd64StaticUsesLines Amd64ProcedureLoop Located LocatedAllocation Gimso SelectTerms SelectRep
  SelectStack SelectCall SelectDriver SelectInv SelectRetained SelectProjection SelectResult SelectRouting
  SelectImportRoots SelectImportResult SelectImportLane SelectRelease SelectCompare ServiceRequest.
From Backend Require SelectRuntime SelectFramed SelectFamilies SelectTrack SelectIndirectRun Lift ExitHistory History
  CallerPending ServiceFirst ServicePrefix OpenLocated OpenReplay.
Import ListNotations.
Local Open Scope Z_scope.

Section Caller.
Variable extra : list Values.ptr.
Variable L : LinkedIR.links.
Variable w : SelectRuntime.world.
Variable md : Syntax.module.
Variable os : list (list (list line)).
Context {rt} (a : addresses rt (output_lines os)) (ge : genv) (route : routing a).
Local Abbreviation E := (LinkedIR.E_link_roots extra L).
Let lo := layout_of md.

Definition history c l := ExitHistory.trace w E (call_memory c) (lc_mem l) /\ ServicePrefix.prefix extra L md ge c l.
Definition cut skip c l pc u := history c l /\ inv_at_by w md os a ge true route skip c l pc u.

Lemma enter c l pc u : Lift.recorded (extra:=extra) w L (inv_by w md os a ge true route) c l pc u ->
  SelectLiveness.reached_by (clos_refl_trans lconfig (ServicePrefix.edge extra L md ge)) md c l -> cut [] c l pc u.
Proof.
  intros [Trace Inv] Path. pose proof Inv as [Ready _ _ _ _ _ _ _ Program _ _].
  exact (conj (conj Trace (ServicePrefix.from_entry extra L md ge w c l Program Ready Path)) Inv).
Qed.

(** Ordinary callers can still use the linked run. They need no
    information about a future service or the comparison it makes. *)
Lemma ordinary skip c l pc u : cut skip c l pc u ->
  SelectTrack.tracking E md ge (fun _ => True)
    (Lift.recorded (extra:=extra) w L (inv_at_by w md os a ge true route skip)) c l pc u.
Proof.
  intros [[Trace [(n & init & first & Neg & Start & Path) _]] Inv].
  split; [now split|]. split; [exact I|]. exists n,init,first. split; [exact Neg|]. split; [exact Start|].
  clear Start Inv Trace. induction Path as [x y Step|x|x y z _ A _ B].
  - apply rt_step. destruct Step as [l next Core|l s xs o m e s0 s1 s2 lf pm ir Lose Site Args [Run _] Bind During Write].
    + now apply OpenLocated.located_core.
    + exact (OpenLocated.located_import _ _ _ _ _ _ _ _ _ _ _ _ Lose Site Args Run Bind During Write).
  - apply rt_refl.
  - eapply rt_trans; eassumption.
Qed.

(** The result producer returns the accepted move before the ordinary
    caller forgets its boundary. The same output memory pays for the
    caller's trace and supplies the cursor for result installation. *)
Theorem resume c l call xs o m v entry parent pl rc ls K ro arrays dest k pc pop :
  let base := call_machine c in let lf := lc_frame l in let f := lf_fn lf in let pm := lo_place lo f in
  let fresh := mkLConfig (with_store lf (refresh (lf_store lf) v)) (lc_callers l) (lc_mem l) (lc_fuel l) in
  history c l -> balance w true c (lc_frame l) (lc_callers l) m -> program_ok md ge -> SelectRuntime.ready w md c ->
  SelectLiveness.reached md ge c l -> OpenReplay.open_replay LinkedIR.E_boundary md ge c l ->
  returns_outside a c /\ services route w md c -> (exists start, label_pc (output_lines os) (call_label c) = Some start) ->
  frame_ready l -> (forall st, let next := resume_at l call m st in
    SelectLocalState.live w md c next v /\ local_roots w md c next v K ro) -> OpenIR.open_site ge (config_of lo l) call ->
  map_option (arg_x ge (view pm (lf_store lf))) (site_args call) = Some xs ->
  LinkedIR.accepted E ge call xs (lc_mem l) o m -> History.paid w (lc_mem l) m ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> dynamic_home pm rc dest -> site_result call = binding_of rc dest ->
  0 <= pop <= stack_slack - 16 -> (forall h, active_frame w md os a c parent fresh (released pop h v)) ->
  backed c v -> chain md base (lc_callers l) parent v ls -> waiting_all w md K m ro v (lc_callers l) ls ->
  SelectRuntime.typed (projection md (waiting_calls l call) (frame_link rc parent :: ls) base entry) w K m ro v ->
  SelectFramed.retained_world w md c m v K ro arrays -> SelectMap.mapped_slots w base K m v ->
  SelectRuntime.lock_state w (bytes v) (tls base) = SelectRuntime.released ->
  SelectRuntime.origin_links w rt -> caller_registers m v K ro (type_of rc dest) k o ->
  (forall p, o = Ret (WPtr p) -> SelectRuntime.home_lower w K m ro v (get_reg S64 RCX v) (ptr_cap p)) ->
  resume_suffix md os pc -> (forall st, let next := resume_at l call m st in
    channel_window md os (lc_frame next) (lc_callers l) rc (channels_of dest) pop pc /\ exists x, site os md x next pc) ->
  force_pieces (module_code_allocated md) = Some os ->
  exists next, lc_mem next = m /\ OpenLocated.open_lstep E ge lo l next /\ ~ item_start os md pc /\
    rep os md (cut (SelectIndirectRun.pending_names true dest)) c next pc v.
Proof.
  intros base lf f pm fresh [Trace Prefix] Reserve Program Ready Reach Replay Outside Origin Control Objects Site Args Safe Paid
    Plan Ctx Framed Home Res Room States Back Chain Size Saved Heap Scan Lock Origins Regs Root Suffix Window Built.
  destruct (CallerPending.resume_fast (OutsideStep:=LinkedIR.accepted E) w md os a route ge c l call xs o m v entry parent
    pl rc ls K ro arrays dest k pc pop Reserve Program Ready Reach Replay Outside Origin Control Objects Site Args
    (conj Safe (proj2 Safe)) Plan Ctx Framed Home Res Room States Back Chain Size Saved Heap Scan Lock Origins Regs Root
    Suffix Window) as (next & Memory & Step & Point & Inv).
  subst m. destruct (ServicePrefix.advance_prefix extra L md ge c l next Program
    (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))) Prefix (ServicePrefix.receipt extra L md ge l next call xs o Step Safe))
    as [After Actual].
  exists next. split; [reflexivity|]. split; [exact Actual|]. split.
  - intros (x & X & Eq). rewrite Eq in Suffix. exact (SelectFamilies.fresh_cut md os Built x X Suffix).
  - exact (conj Point (conj (conj (ExitHistory.returned _ _ _ _ _ _ _ _ _ Trace Safe Paid) After) Inv)).
Qed.

(** A fresh instruction cannot be a return suffix. The active frame
    of an outermost caller therefore starts at its own call machine. *)
Lemma outer_frame c l x u b body j : force_pieces (module_code_allocated md) = Some os -> In x (items md) ->
  inv_by w md os a ge true route c l (start os x) u -> lc_callers l = [] -> lf_at (lc_frame l) = Exec b body j ->
  frame_ready l /\ active_frame w md os a c (call_machine c) l u.
Proof.
  intros Built X [_ _ _ _ _ _ Phase _ _ _ _] Empty At.
  change (phase w md os a c l (start os x) u) in Phase.
  remember (start os x) as pc in Phase. destruct Phase as [inner fr st cs fuel pc v Fr _ _ _ _|
    l pc v Frame [s State] _|l pc v rc d Resume _ _|inner f first st cs fuel pc v Promotion].
  - unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
    injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in At. destruct (variadic_func _); discriminate.
  - destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & _). rewrite Empty in Chain.
    inversion Chain; subst. now split.
  - subst pc. now elim (SelectFamilies.fresh_cut md os Built x X).
  - discriminate.
Qed.
End Caller.

From Nanofil Require Import Maps Machine.
From Backend Require Import Text Plan Amd64Flow Amd64Labels Amd64LoopGuard SelectRuntime SelectFramedSafety
  SelectImport EmitInst SelectReturn SelectFastSetup SelectLiveness ServiceRequest SelectCompare.
From Backend Require ServiceDispatch ServiceBoundary SelectWindows SelectDynamicForm SelectGenericSetup OpaqueSite
  OpaqueService PrivateHeap SharedExit BufferedOrigin PacketRoot ServiceGuard ServiceBranch ServiceSetup SelectRun
  SelectDirect OpaqueMachine.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The cut supplies both histories and the active frame at the check.
    The two read grants still belong to the comparison and the selected
    packet, respectively. Neither survives the reply. *)
Theorem generic extra svc L w md os {rt} (a : addresses rt (output_lines os)) ge (route:routing a)
    c st locals m fuel q b u x ord eb off op idx dst p sig size cells need results tag y leaf :
  let f := fn x in let rc := context x in let lo := layout_of md in
  let check := Let (operand q) F CheckFunction [Tmp p] in let raw := code q :: rest q in
  let l := cursor f st locals [] (label q) (check :: raw) (branch q) m fuel in
  let lower := cursor f (ServiceGuard.checked_store st q) locals [] (label q) raw (branch q) m fuel in
  let pc := start os x in let lab := local_label (rc_cx rc) (eb_label eb) (decimal idx) "generic" in
  let E := ServiceBoundary.effect extra svc L in
  let result := SharedExit.at_label_by (ServiceBoundary.runs extra svc L) E w ge c in
  let owned := fun d mem v addr n r => FileCall.owned d mem v addr n r \/
    (d = c /\ mem = m /\ ((reaches route c (S (pc + List.length (guard_lines rc p))) v /\
      OpaqueMachine.tag_access (base q) addr n r) \/
      exists first, let next := lower in
        local_path ge lo [] l next /\ label_pc (output_lines os) lab = Some first /\
        ServiceBranch.eligible extra svc L w md os a ge route (base q) b c next q
          (first + List.length (SelectGenericSetup.setup rc (args q)))%nat v /\
        OpaqueSite.request_read ge lo next (config_of lo next) q v addr n r)) in
  cut extra L w md os a ge route [] c l pc u -> honest w rt -> reaches route c pc u ->
  (local_objects f <> [] -> 2^47 <= fst (local_space w) /\ stable w /\
    PrivateHeap.registered extra m /\ InitialCaps.sources_ok ge (actual q) m) ->
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> SelectDriver.action x = Instruction ord eb off op ->
  SelectDynamicForm.decode op = Some (idx,dst,p,sig,args q,size,cells,need,results) ->
  SelectFamilies.fam_dynamic_for true md x = true -> dest q = binding_of rc dst ->
  placed_at (output_lines os) pc (emitted x) ->
  (forall block, nth_error (fn_blocks f) ord = Some block -> SelectDirect.call_suffix block eb off = check :: raw) ->
  lookup p (view (lo_place lo f) st) = Some (WPtr (OpaqueService.pointer (base q))) -> In (base q) (ge_opaque ge) ->
  tag <> sig ->
  (outside_function w (base q) -> Abi.call_signature (dest q) (args q) = Some sig ->
    ServiceSetup.selected a w q sig tag (symbol_name b)) ->
  evaluated ge (config_of lo lower) q ->
  ServiceDispatch.routed a (SelectRun.leaves (policy_of route)) (symbol_name b) ->
  ServiceBranch.supplies extra svc L w md os a ge route (base q) b ->
  SelectFamilies.fam_return y = true ->
  SelectDriver.site os md y (resume_at l (continuation l q) m st) (SelectWindows.finish os x) ->
  stays_on route (emitted y) -> BufferedOrigin.fixed_buffer c = false -> PacketRoot.adapter c = false ->
  run_by route (OutsideStep:=E) owned result ge lo (cuts os md)
    (fun _ z j t => exists o mem e, local_path ge lo [] l lower /\
      OpaqueService.returns extra svc ge (config_of lo lower) (reply q o mem) e /\
      exists next, OpaqueService.lstep_with extra E svc ge lo (Some (reply q o mem)) z next /\
        run_by route (OutsideStep:=E) FileCall.owned result ge lo (cuts os md) leaf c false next j t)
    c false l pc u.
Proof.
  intros f rc lo check raw l lower pc lab E result owned [[Trace [Prior Replay]] Inv] Honest Reach Laws Built Unique Item.
  destruct (outer_frame w md os a ge route c l x u (label q) (check :: raw) (branch q) Built Item Inv eq_refl eq_refl)
    as [Control State].
  exact (ServiceFirst.generic extra svc L w md os a ge route c st locals m fuel q b u x ord eb off op idx dst p sig
    size cells need results tag y leaf Inv Trace Prior Replay Honest Control State Reach Laws Built Unique Item).
Qed.
