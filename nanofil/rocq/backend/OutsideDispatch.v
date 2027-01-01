(** A caller reads its arguments from a decoded pointer call. A mismatch
    recovers the existing adapter row. On a match the caller runs the
    guard and sends those arguments to the named service. *)
From Stdlib Require Import String List ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Semantics ExternalMachine.
From Backend Require Import Asm SelectTerms Plan Layout Regs Amd64Word Amd64Machine Amd64Flow
  Amd64File Amd64AuditCompiler Amd64StaticUsesLines Amd64LoopGuard Located Gimso SelectRep
  SelectStack SelectCall SelectDriver SelectRuntime SelectInv SelectRetained SelectMoves SelectFragment
  SelectAdapterFrame OpenLocated OpenReplay SelectImport SelectImportResult SelectImportLane
  SelectRouting SelectCrossEdge ImageViews SelectReturn SelectAccessStep SelectAuxSlot SelectFastCall
  SelectImportRoots SelectProjection Amd64Step Amd64ProcedureLoop Amd64Labels FunctionImage SelectTrack FileCuts.
From Backend Require DirectManifest NextChoice OutsideRow OutsideChoice OutsideEvidence Indirect Inventory
  CallerInputs PacketCrossInputs SelectFamilies ImageEnvironment
  SelectDynamicForm SelectSuspended SelectMixed SelectMixedWire SelectReservation SelectFastWindow
  SelectIndirectSetup SelectIndirectRun SelectFastPrefix CallerFast PacketPrefix PacketSendFast
  OutsideService PacketOutsideService ServiceBoundary BufferedOrigin BufferedBase FixedSender BufferEntry
  Ledger ExitHistory SelectRun ImagePolicy SelectRoutes ImageFold.
Import ListNotations.
Local Open Scope Z_scope.

(** The selected instruction fixes the start of the guard. The last
    line of the send must be the fast call in the loaded file. *)
Definition final_pc os item eb idx p sig args :=
  Nat.pred (start os item + List.length (SelectFastWindow.prefix (context item) (eb_label eb) idx p sig) +
    List.length (SelectIndirectSetup.fast_send (context item) (Abi.fast_args args))).

Definition checked_pc (A:file) os item := match SelectDriver.action item with
  | Instruction _ eb _ op => match SelectDynamicForm.decode op with
    | Some (idx,_,p,sig,args,_,_,_,_) => let q := final_pc os item eb idx p sig args in
      match nth_error (code A) q with
      | Some line => if ImageFold.line_dec line fast_line then Some q else None
      | None => None end
    | None => None end
  | _ => None end.

Lemma exact_pc A os item ord eb pos op idx dest p sig args size cells need results q :
  SelectDriver.action item = Instruction ord eb pos op ->
  SelectDynamicForm.decode op = Some (idx,dest,p,sig,args,size,cells,need,results) ->
  checked_pc A os item = Some q ->
  q = final_pc os item eb idx p sig args /\ nth_error (code A) q = Some fast_line.
Proof.
  intros Act Dec. unfold checked_pc. rewrite Act,Dec. cbv zeta.
  destruct (nth_error _ _) as [line|] eqn:At; [|discriminate].
  destruct (ImageFold.line_dec _ _) as [->|]; [|discriminate]. injection 1 as <-. now split.
Qed.

Definition grant {count:nat} {extra:list Values.ptr} (raw:Fin.t count -> file) locate (V : @views count) providers
    (abort:Indirect.decoder) shared i T os item :=
  match SelectDriver.action item with
  | Instruction _ _ _ op => match SelectDynamicForm.decode op, checked_pc (raw i) os item with
    | Some (_,out,_,sig,args,_,_,_,_), Some q =>
      OutsideEvidence.outside (extra:=extra) raw locate V providers abort shared i q T sig
        (binding_of (context item) out) args
    | _,_ => False end
  | _ => False end.

Section Dispatch.
Context {count:nat} (raw : Fin.t count -> file) (locate : Z -> option (Fin.t count * nat))
  (V : @views count) (providers:list (name * Fin.t count)) (i : Fin.t count) (D : footprint)
  (shared : Z -> option string) (abort : Indirect.decoder).
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let w := active_world V i D.
Let A := files i.
Let ge := env A.
Let md := program A.
Let lo := layout_of md.
Let L := NextChoice.links files owner.

(** Both callers enter at the first instruction of the guard. The
    argument proof supplies words for the frame after that guard.
    The helper owes a reply only at the call that ends the send. *)
Context {extra:list Values.ptr} (svc:OpaqueService.service) (relocate:Fin.t count -> string -> option Z)
  (os:list (list (list line))) (a:addresses (rt A) (output_lines os)) (mode:routing a)
  (c:function_call) (before l:lconfig) (call:call_site) (xs:list Values.word)
  (parent initial:machine) (pl:Plan.plan) (item:plan_item) (dest:SelectImportLane.output)
  (ord pos:nat) (eb:eblock) (op:einst) (p:name) (idx aux base sig size need:Z)
  (cells results:list Plan.cell).
Let pc := start os item.
Let rc := context item.
Let b := eb_label eb.
Let lf := lc_frame l.
Let f := lf_fn lf.
Let pm := lo_place lo f.
Let args := site_args call.
Let n := site_name call.
Let code := output_lines os.
Let guard := SelectFastWindow.prefix rc b idx p sig.
Let send := SelectIndirectSetup.fast_send rc (Abi.fast_args args).
Let hit := (pc + List.length guard)%nat.
Let last := (hit + List.length send)%nat.
Let R := fun u lw cap => forall K ro, active_demands w md c l u K ro -> home_lower w K (lc_mem l) ro u lw cap.
Let tag := OutsideRow.object_tag (at_file V i) n.
Let routed := fun run : Prop => if sig =? tag then run else
  OutsideEvidence.adapter (extra:=extra) raw locate V providers abort i n base (binding_of rc dest) args.
Hypothesis Listing : A = File md code (rt A) a ge (table A).
Hypothesis Policy : forall z t, SelectRun.leaves (policy_of mode) z t = ImagePolicy.leaves files locate relocate i z t.
Hypothesis Reserve : balance w true c lf (lc_callers l) (lc_mem l).
Hypothesis Sources : forall d, saved_row (waiting_calls l call) d -> InitialCaps.sources_ok ge (map Values.WPtr extra ++ xs)%list (lc_mem l).
Hypothesis Laws : local_objects f <> [] -> 2^47 <= fst (local_space w) /\ stable w.
Hypothesis Program : program_ok md ge.
Hypothesis Honest : honest w (rt A).
Hypothesis Reach : open_reached LinkedIR.E_boundary md ge c l.
Hypothesis Replay : open_replay LinkedIR.E_boundary md ge c l.
Hypothesis Origin : exists start, label_pc code (call_label c) = Some start.
Hypothesis Roots : resident w md c before initial.
Hypothesis Control : frame_ready l.
Hypothesis Cells : SelectLocalState.live w md c before initial.
Hypothesis Member : In (IFunc f) md.
Hypothesis Suffix : SelectSuspended.call_suffix (resume_frame_at call lf (lf_store lf)).
Hypothesis Path : open_reached LinkedIR.E_boundary md ge c before.
Hypothesis Steps : SelectLiveness.local_path ge lo [] before l.
Hypothesis Mem : lc_mem l = lc_mem before.
Hypothesis CS : lc_callers l = lc_callers before.
Hypothesis Fn : lf_fn (lc_frame before) = f.
Hypothesis Locals : lf_locals lf = lf_locals (lc_frame before).
Hypothesis First : forall label, lf_at (lc_frame before) <> Enter label None.
Hypothesis Ghost : only_ghosts (lf_store (lc_frame before)) (lf_store lf).
Hypothesis Pending : pending_locals l = pending_locals before.
Hypothesis Pair : pair_input rc parent initial (Tmp p) base base.
Hypothesis Plan : Abi.lower_function (Abi.module_symbols md) f = Some pl.
Hypothesis Ctx : allocated_context (Abi.module_symbols md) f pl = Some rc.
Hypothesis Framed : rc_framed rc = true.
Hypothesis Depth : SelectRep.depth rc mod 16 = 0.
Hypothesis Home : dynamic_home pm rc dest.
Hypothesis Res : site_result call = binding_of rc dest.
Hypothesis Site : indirect_site ge (config_of lo l) call.
Hypothesis Pin : function_lower w n = Some base.
Hypothesis Family : SelectFamilies.fam_dynamic_for true md item = true.
Hypothesis Act : SelectDriver.action item = Instruction ord eb pos op.
Hypothesis Dec : SelectDynamicForm.decode op = Some (idx,dest,p,sig,args,size,cells,need,results).
Hypothesis Item : In item (items md).
Hypothesis Current : f = fn item.
Hypothesis Args : map_option (arg_x ge (view pm (lf_store lf))) args = Some xs.
Hypothesis Own : owner n = None.
Hypothesis Grant : exists q, checked_pc (raw i) os item = Some q /\
  OutsideEvidence.row (extra:=extra) raw locate V providers abort shared i q n base sig (binding_of rc dest) args.
Hypothesis Placed : placed_at code pc (guard ++ send)%list.
Hypothesis Inside : forall h, (pc < h < last)%nat -> cuts os md h = false.
Hypothesis Slot : slot (rc_cx rc) KAux = Some aux.
Hypothesis Aux : aux_slot rc pm aux = true.
Hypothesis Machine : SelectRouting.reaches mode c pc initial.
Hypothesis Return : resume_suffix md os last.
Hypothesis Window : forall st m, let next := resume_at l call m st in
  channel_window md os (lc_frame next) (lc_callers next) rc (channels_of dest) (SelectReservation.reservation (Abi.fast_args args)) last /\
  exists y, SelectDriver.site os md y next last.

Lemma bound : (last < List.length code)%nat.
Proof.
  pose proof (proj1 (proj1 (Window (lf_store lf) (lc_mem l)))) as At.
  apply nth_error_Some. specialize (At 0%nat). rewrite Nat.add_0_r in At.
  unfold SelectReservation.release in At. destruct (_ >? _) in At; destruct (channels_of dest) in At;
    specialize (At _ eq_refl); unfold code; congruence.
Qed.

(** On a miss we return the original adapter obligation to its handler.
    On a hit the row supplies both the binding and the service at the
    call instruction immediately before the result window. *)
Lemma consume how (run:Prop) :
  (forall g x key, OutsideChoice.selected owner files locate i w shared call sig g x key ->
    (forall v, OutsideService.service (extra:=extra) files locate i w shared how c l call xs g sig x key (Nat.pred last) v) -> run) ->
  routed run.
Proof.
  intro Fast. destruct Grant as (q & At & Row).
  destruct (exact_pc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Act Dec At) as [-> _].
  unfold routed.
  destruct (Z.eqb_spec sig tag) as [Same|Miss].
  - destruct (OutsideEvidence.hit raw locate V providers abort shared i (Nat.pred last) n base sig _ _ Own Same Row)
      as (g & x & key & Offer).
    destruct (Offer D call eq_refl Res eq_refl) as (_ & _ & Choice & Service).
    exact (Fast g x key Choice (Service how c l xs)).
  - exact (proj1 (OutsideEvidence.mismatch raw locate V providers abort shared i (Nat.pred last) n base sig _ _ Own Miss) Row).
Qed.

(** The guard chooses the entry before the caller requests an atomic
    frame. Only the selected service can owe this stronger reply. *)
Definition supply (cold:bool) how := if cold then
  forall g x key, OutsideChoice.selected owner files locate i w shared call sig g x key ->
    forall v, OutsideService.framed (extra:=extra) files locate i w shared how c l call xs g sig x key (Nat.pred last) v
  else True.

Lemma consume_by cold how (run:Prop) : supply cold how ->
  (forall g x key, OutsideChoice.selected owner files locate i w shared call sig g x key ->
    (forall v, OutsideService.service_by (extra:=extra) files locate i w shared cold how c l call xs g sig x key (Nat.pred last) v) -> run) ->
  routed run.
Proof.
  intros Extra Fast. apply (consume how). intros g x key Choice Service.
  apply (Fast g x key Choice). destruct cold; [exact (Extra g x key Choice)|exact Service].
Qed.

Theorem fixed_with cold {result:FileCall.exit_contract} (LocalExit:SelectCall.local_exit result) :
  supply cold BufferedOrigin.ordinary ->
  ready w md c -> returns_outside a c /\ services mode w md c ->
  active_frame w md os a c parent before initial -> backed c initial ->
  ExitHistory.trace w (OutsideService.history (extra:=extra) svc L cold) (call_memory c) (lc_mem l) ->
  routed (run_by mode (OutsideStep:=OutsideService.execution (extra:=extra) svc L cold) FileCall.owned result ge lo (cuts os md)
    (rep os md (OutsideService.recorded_by (extra:=extra) svc L w cold
      (inv_at_by w md os a ge true mode (SelectIndirectRun.pending_names true dest)))) c false before pc initial).
Proof.
  intros Extra Ready Outside State Back Trace. apply (consume_by cold BufferedOrigin.ordinary _ Extra). intros g x key Choice Service.
  destruct (CallerInputs.dynamic raw V providers i D os a item ord eb pos op idx dest p sig size cells need results call c l parent xs
    Family Act Dec Item Current Program Ready Reach Site Args) as (_ & _ & _ & Mixed).
  destruct (OutsideChoice.facts owner files locate i w shared _ _ _ _ _ Choice) as (Link & Obj & Room).
  pose proof Choice as (_ & Bind & Shared & Good).
  destruct (linked_functions _ _ Honest _ _ Pin) as [Symbol Header].
  pose proof Roots as (K & ro & ar & Heap & _). specialize (Header _ _ (history_at _ _ _ _ _ _ _ _ Heap)).
  destruct (SelectRoutes.placed_split _ _ _ _ Placed) as [Guard Send].
  destruct (here _ _ _ _ _ _ _ _ State) as (pl' & rc' & P & C & Body).
  rewrite Fn,Plan in P. injection P as <-. rewrite Fn,Ctx in C. injection C as <-. rewrite Fn in Body.
  pose proof Program as (Valid & Plain & Reads & Env).
  assert (Positive : (hit < last)%nat).
  { unfold last,send,SelectIndirectSetup.fast_send,EmitInst.entry_call. rewrite !length_app. cbn [List.length]. lia. }
  refine (SelectFastPrefix.fast_prefix LocalExit w md os a ge mode c parent before l initial pl rc aux p n base sig sig x pc pc b idx _
    Valid Plain Reads Env Honest Ready Path State Back Roots Steps Mem CS (eq_sym Fn) Locals First (fun z => proj2 (proj2 (proj2 Control)) z None) Ghost
    _ _ _ _ Slot Cells Pending Pair Header Symbol Pin (or_introl Obj) _ Guard _ Machine _).
  - rewrite Fn. exact Plan.
  - rewrite Fn. exact Ctx.
  - rewrite Fn. exact Body.
  - rewrite Fn. exact Aux.
  - congruence.
  - intros h H. apply Inside. unfold hit,guard in *. lia.
  - rewrite Z.eqb_refl. intros u Reached At Back' Live Local Word. destruct (Mixed u At) as [zs Given].
    pose proof (slot_range _ _ _ _ (proj1 (aux_slot_ok _ _ _ _ _ Aux (area _ _ _ _ _ _ _ _ At _ _ Plan Ctx)))) as Range.
    refine (CallerFast.fast_segment LocalExit w md os a ge mode c parent u l hit pl rc aux base _ (R u) args xs zs _
      Ready Back' Live At Plan Ctx Framed Slot Range Word Given Room Send _ Reached _).
    + intros h H. apply Inside. unfold last,hit,send in *. lia.
    + intros j v t End _ Hist (_ & Map & BP & Regs) SP Bytes _ Packet Line Quiet.
      assert (Base : get_reg S64 RSI t = base).
      { unfold t,prepare_fast. rewrite get_set_reg_same by easy. apply wrap_small. pose proof (proj1 Header). change (0 <= base < 2^64). lia. }
      fold send last in End. pose proof bound as Bound. pose proof Return as Ret. pose proof Window as Win.
      specialize (Service t). rewrite <- End in Service,Bound,Ret,Win.
      refine (OutsideService.run_with svc L files locate i w shared relocate cold os a mode c l call base sig j t x key g parent u pl rc dest xs zs
        Listing Policy Reserve Trace Sources Laws Program Ready Honest Reach Replay Outside Origin At Back' Live Control Local Member Suffix
        Plan Ctx Framed Depth Home Res Site Link Pin Bind Shared Good Service Given Base Hist Map SP _ Bytes BP _ Bound Line (Packet _) Ret Win).
      * change (get_reg S64 RDI (set_reg S64 RDI (tls parent) v) = tls parent). rewrite get_set_reg_same by easy. apply wrap_wrap.
      * intros r _. destruct r; apply Regs.
Qed.

Definition fixed {result} (LocalExit:SelectCall.local_exit result) := fixed_with false LocalExit I.
Definition fixed_framed {result} := @fixed_with true result.

(** The buffered caller keeps its private frame across the guard and
    passes the updated anchor to the send and return proofs. *)
Theorem buffered_with cold events priv how :
  let step := PacketOutsideService.effect_by (extra:=extra) svc L cold events in
  supply cold how ->
  FixedSender.ready w md c how -> BufferedBase.anchor w md os a how c priv initial ->
  BufferedBase.setup w md c priv -> returns_outside a c /\ BufferedBase.support w md os a mode c ->
  active_frame w md os a priv parent before initial -> FixedSender.backed c initial ->
  Ledger.account w (call_memory c) (lc_mem l) -> open_reached step md ge c l ->
  routed (run_by mode (OutsideStep:=step) BufferEntry.owned (BufferedBase.checked step w ge) ge lo (cuts os md)
    (BufferedBase.either w md os a how step ge mode c) c false before pc initial).
Proof.
  intros step Extra Source Anchor Ready Outside State Back Trace Actual. apply (consume_by cold how _ Extra). intros g x key Choice Service.
  destruct (PacketCrossInputs.dynamic raw V providers i D os a item ord eb pos op idx dest p sig size cells need results call c priv l parent xs how
    Family Act Dec Item Current Program Source Reach Site Args) as (_ & _ & _ & Mixed).
  destruct (OutsideChoice.facts owner files locate i w shared _ _ _ _ _ Choice) as (Link & Obj & Room).
  pose proof Choice as (_ & Bind & Shared & Good).
  destruct (linked_functions _ _ Honest _ _ Pin) as [Symbol Header].
  pose proof Roots as (K & ro & ar & Heap & _). specialize (Header _ _ (history_at _ _ _ _ _ _ _ _ Heap)).
  destruct (SelectRoutes.placed_split _ _ _ _ Placed) as [Guard Send].
  destruct (here _ _ _ _ _ _ _ _ State) as (pl' & rc' & P & C & Body).
  rewrite Fn,Plan in P. injection P as <-. rewrite Fn,Ctx in C. injection C as <-. rewrite Fn in Body.
  pose proof Program as (Valid & Plain & Reads & Env).
  assert (Positive : (hit < last)%nat).
  { unfold last,send,SelectIndirectSetup.fast_send,EmitInst.entry_call. rewrite !length_app. cbn [List.length]. lia. }
  refine (PacketPrefix.fast_prefix w md os a ge mode c priv parent before l initial pl rc aux p n base sig sig x pc pc b idx _
    Valid Plain Reads Env Honest Ready Anchor Path State Back Roots Steps Mem CS (eq_sym Fn) Locals First (fun z => proj2 (proj2 (proj2 Control)) z None) Ghost
    _ _ _ _ Slot Cells Pending Pair Header Symbol Pin (or_introl Obj) _ Guard _ Machine _).
  - rewrite Fn. exact Plan.
  - rewrite Fn. exact Ctx.
  - rewrite Fn. exact Body.
  - rewrite Fn. exact Aux.
  - congruence.
  - intros h H. apply Inside. unfold hit,guard in *. lia.
  - rewrite Z.eqb_refl. intros u Reached At Back' Live Local Anchor2 Word. destruct (Mixed u At) as [zs Given].
    pose proof (slot_range _ _ _ _ (proj1 (aux_slot_ok _ _ _ _ _ Aux (area _ _ _ _ _ _ _ _ At _ _ Plan Ctx)))) as Range.
    refine (PacketSendFast.fast_segment w md os a ge mode c priv parent u l hit pl rc aux base _ (R u) args xs zs _
      Ready Anchor2 Back' Live At Plan Ctx Framed Slot Range Word Given Room Send _ _).
    + intros h H. apply Inside. unfold last,hit,send in *. lia.
    + intros j v t End Hist (_ & Map & BP & Regs) SP Bytes _ Packet Line Quiet.
      assert (Base : get_reg S64 RSI t = base).
      { unfold t,prepare_fast. rewrite get_set_reg_same by easy. apply wrap_small. pose proof (proj1 Header). change (0 <= base < 2^64). lia. }
      fold send last in End. pose proof bound as Bound. pose proof Return as Ret. pose proof Window as Win.
      specialize (Service t). rewrite <- End in Service,Bound,Ret,Win.
      refine (PacketOutsideService.run_with svc L files locate i w shared relocate cold events (how:=how) os a mode c priv l call base sig j t x key g parent u pl rc dest xs zs
        Listing Policy Reserve Trace Actual Sources Laws Source Anchor2 Program Ready Honest Reach Replay Outside Origin At Back' Live Control Local Member Suffix
        Plan Ctx Framed Depth Home Res Site Link Pin Bind Shared Good Service Given Base Hist Map SP _ Bytes BP _ Bound Line (Packet _) Ret Win).
      * change (get_reg S64 RDI (set_reg S64 RDI (tls parent) v) = tls parent). rewrite get_set_reg_same by easy. apply wrap_wrap.
      * intros r _. destruct r; apply Regs.
Qed.
Definition buffered events priv how := buffered_with false events priv how I.
Definition buffered_framed := buffered_with true true.
End Dispatch.

(** Startup pairs each outside contract with a proof that the target
    cannot be an unnamed function. Changing the row preserves that proof. *)
Lemma legacy {count:nat} {extra:list Values.ptr} raw locate (V : @views count) providers abort shared i pc
    T item ord eb off op idx out p tag args size cells need results :
  Indirect.outside (extra:=extra) raw locate V providers T abort i item /\ Indirect.clear raw V providers i item ->
  SelectDriver.action item = Instruction ord eb off op ->
  SelectDynamicForm.decode op = Some (idx,out,p,tag,args,size,cells,need,results) ->
  OutsideEvidence.outside (extra:=extra) raw locate V providers abort shared i pc T tag (binding_of (context item) out) args /\
  Indirect.clear raw V providers i item.
Proof.
  intros [Old Clear] Act Dec. split; [|exact Clear]. intros n b Out Own.
  unfold Indirect.outside in Old. rewrite Act,Dec in Old.
  destruct (Old n b Out) as (g & arm & generic & key & Decl & Route & Rows).
  destruct arm. unfold OutsideEvidence.row,OutsideChoice.choose. rewrite Own,Route.
  exists g,generic,key. now split.
Qed.

(** The old outside premise demands an adapter even for a matching
    signature. No such row can justify the fast branch. *)
Lemma adapter_only {count:nat} raw locate (V : @views count) providers extra T abort i item
    ord eb off op idx out p sig args size cells need results n b :
  Indirect.outside (extra:=extra) raw locate V providers T abort i item ->
  SelectDriver.action item = Instruction ord eb off op ->
  SelectDynamicForm.decode op = Some (idx,out,p,sig,args,size,cells,need,results) ->
  Inventory.outside T n b -> OutsideRow.object_tag (at_file V i) n = sig -> False.
Proof.
  intros Old Act Dec Out Equal. unfold Indirect.outside in Old. rewrite Act,Dec in Old.
  destruct (Old n b Out) as (g & arm & generic & key & _ & Route & _).
  unfold OutsideRow.route in Route. rewrite Equal,Z.eqb_refl in Route. discriminate.
Qed.
