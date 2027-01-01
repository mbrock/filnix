(** A caller can expect a pointer even when the function in another
    file returns an integer. We show that the machine and the IR
    interpret the returned word in the same way. *)

From Stdlib Require Import List ZArith Lia Relations.
From Nanofil Require Import Syntax Values Semantics Single ExternalMachine.
From Backend Require Import SelectTerms Regs Amd64Word Amd64Memory Amd64Machine Amd64File Amd64Labels
  Amd64LoopGuard Amd64AuditCompiler Amd64StaticUsesLines Located LocatedAllocation SelectRep SelectStack
  SelectCall SelectDriver SelectRuntime SelectFramed SelectInv SelectRetained SelectProjection OpenIR
  OpenLocated OpenReplay SelectImportLive SelectImportResult SelectImportRoots SelectAdapterStep
  SelectAdapterCopy SelectAdapterRoots SelectIndirectLink SelectMoves SelectRouting.
From Backend Require LocatedLive LocatedNeed LocatedTyped SelectImport SelectFreeLocated IndirectCopy.
Import ListNotations.
Local Open Scope Z_scope.

Lemma copied_import {OutsideStep : OpenIR.effect} md ge l site xs m v x cap out o :
  let lo := layout_of md in let lf := lc_frame l in let pm := lo_place lo (lf_fn lf) in
  open_site ge (config_of lo l) site -> map_option (arg_x ge (view pm (lf_store lf))) (site_args site) = Some xs ->
  LinkedIR.accepted OutsideStep ge site xs (lc_mem l) o m ->
  (exists ys, result_packet (site_result site) o ys) ->
  (match site_result site with CVoid => o = RetVoid | CResult _ k => o = Ret (receive k x cap) | _ => False end) ->
  copied pm (lf_store lf) v x cap (site_result site) out -> open_lstep (LinkedIR.accepted OutsideStep) ge lo l (resume_at l site m out).
Proof.
  intros lo lf pm Site Args Effect [ys Packet] Result Copy. destruct (site_result site) as [|d k|ds] eqn:Res; try contradiction; subst o.
  - change (out = refresh (lf_store lf) v) in Copy. subst out.
    refine (bind_import (LinkedIR.accepted OutsideStep) md ge l site xs m v Site Args RetVoid _ (view pm (lf_store lf)) Effect _ _);
      rewrite Res; [reflexivity|]. split; [intros n t C [Bad|Bad]; easy|auto].
  - destruct Copy as (Kind & Temp & Only & Read & Other).
    refine (bind_one (LinkedIR.accepted OutsideStep) md ge l site xs m v Site Args out d k _ _ Res Effect _ Temp Only Read Other).
    exact (LocatedTyped.canonical_at_class _ _ (proj1 (proj2 Packet))).
Qed.

(** Copying the packet restores the same frame for named and unnamed
    calls. The caller supplies the IR rule that binds this particular
    packet and preserves the other live pointers. *)
Theorem resume_copy {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge (route:routing a) c l site o m v entry parent pl rc
    ls K ro arrays dest inner body pc exc retok finish (after : function_call -> lconfig -> nat -> machine -> Prop) :
  let lo := layout_of md in let base := call_machine c in let lf := lc_frame l in let f := lf_fn lf in let pm := lo_place lo f in
  let fresh := mkLConfig (with_store lf (refresh (lf_store lf) v)) (lc_callers l) (lc_mem l) (lc_fuel l) in
  let lines := copy_lines rc dest exc retok finish in let last := (pc + length lines)%nat in
  program_ok md ge -> ready w md c -> In (IFunc f) md ->
  frame_ready l -> (forall st, let next := resume_at l site m st in
    SelectLocalState.live w md c next v /\ local_roots w md c next v K ro) ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> SelectImportLane.dynamic_home pm rc dest -> site_result site = SelectImportLane.binding_of rc dest ->
  active_frame w md os a c parent fresh v -> backed c v -> chain md base (lc_callers l) parent v ls ->
  waiting_all w md K m ro v (lc_callers l) ls ->
  typed (projection md (waiting_calls l site) (frame_link rc parent :: ls) base entry) w K m ro v ->
  retained_world w md c m v K ro arrays -> origin_links w rt -> SelectMap.mapped_slots w base K m v ->
  lock_state w (bytes v) (tls base) = released -> tls (call_machine inner) = tls base ->
  Z.land (get_reg S8 RAX v) 1 = 0 -> library_payload w K m ro inner v (site_result site) body o -> unique_labels (output_lines os) = true ->
  placed_at (output_lines os) pc lines -> (forall i, (pc <= i < last)%nat -> cuts os md i = false) ->
  (forall x cap st, let next := resume_at l site m st in
    (fn_ret (call_function inner) = RVoid -> x = 0 /\ cap = CNone) ->
    (match site_result site with CVoid => o = RetVoid | CResult _ k => o = Ret (receive k x cap) | _ => False end) ->
    copied pm (lf_store lf) v x cap (site_result site) st ->
    SelectForwardWindow.vacant f (lf_at (lc_frame next)) /\
    (forall n, LocatedNeed.needed f (lf_at (lc_frame next)) n -> In (n,P) (function_temps f) ->
      ~ In n (result_names (site_result site)) -> read_temp pm st n P = read_temp pm (lf_store lf) n P) /\
    forall t,
    frame_ready next -> backed c t -> active_frame w md os a c parent next t ->
    resident w md c next t /\ SelectLocalState.live w md c next t ->
    exists state, open_lreachable OutsideStep ge lo l state /\
    run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md) after c (cuts os md last) state last t) ->
  run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md) after c (cuts os md pc) l pc v.
Proof.
  intros lo base lf f pm fresh lines last Program Ready Member Control Objects Plan Ctx Framed Home Res
    State Back Chain Size Saved Heap Origins Scan Lock TLS Clear (Space & x & lw & cap & [Data Shadow] & Root & Value & Result)
    Unique Here Inside End.
  assert (Len : SelectImportLane.binding_of rc dest <> CVoid -> 8 <= get_reg S64 RDX v < 2^64).
  { rewrite <- Res. destruct (site_result site); easy. }
  pose proof Program as (V & Plain & Reads & Env).
  destruct (here _ _ _ _ _ _ _ _ State) as (q & r & A & B & Body).
  change (Abi.lower_function (Abi.module_symbols md) f = Some q) in A. rewrite Plan in A. injection A as <-.
  change (allocated_context (Abi.module_symbols md) f pl = Some r) in B. rewrite Ctx in B. injection B as <-.
  pose proof (body_frame _ _ _ _ _ Body) as Frame.
  rewrite TLS in Data,Shadow. assert (LW : wrap S64 lw = lw) by (rewrite <- Shadow; apply wrap_small,read_at_range).
  refine (IndirectCopy.copy_result a route c ge (cuts os md) after result md l lf x lw cap parent v rc pl dest pc exc retok finish
    Unique Here Inside V Member Ctx (initial_cc _ _ _ Ready) Back (bounds_at _ _ _ _ _ _ _ _ State)
    (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Chain))) Framed (area _ _ _ _ _ _ _ _ State pl rc Plan Ctx)
    Body _ Home Clear Len _ LW Data Shadow _).
  - assert (Eq : pm = allocated_placement f pl rc).
    { change (function_placement (Abi.module_symbols md) f = allocated_placement f pl rc). unfold function_placement. now rewrite Plan,Ctx. }
    change (forall d k e, In (d,k) (pm_temps pm) -> occupies pm d k (HSlot e) -> slot_ok rc parent v e).
    rewrite Eq. intros. eapply (slots _ _ _ _ _ _ _ _ State pl rc); eassumption.
  - rewrite <- Data. apply wrap_small,read_at_range.
  - intros out t Copy Installed. rewrite <- Res in Copy.
    assert (Void : fn_ret (call_function inner) = RVoid -> x = 0 /\ cap = CNone).
    { intro Eq. rewrite Eq in Value. destruct body; try contradiction. tauto. }
    destruct (End x cap out Void Result Copy) as (Empty & Keep & Finish).
    set (next := resume_at l site m out) in *.
    pose proof Installed as (New & Local & Map & Writes).
    assert (Current : active_frame w md os a c parent next t).
    { refine (keep_frame_local w md os a _ _ _ _ next t Ready State _ eq_refl Map eq_refl Local).
      exists pl,rc. exact (conj Plan (conj Ctx New)). }
    assert (Control' : frame_ready next).
    { destruct Control as (_ & Locals & Fuel & _). split; [reflexivity|]. split; [exact Locals|]. split; [exact Fuel|intros; discriminate]. }
    destruct (Objects out) as [Live Homes]. apply (Finish t); try assumption.
    + unfold backed. now rewrite Map.
    + assert (World : retained_on w md c next v K ro arrays).
      { destruct Heap as (cfg & Eq & Heap). destruct Heap. rewrite Eq in *. constructor; assumption. }
      destruct (copy_cases md parent v rc lf dest x cap lw out t V Member Home Installed) as [[Separate Scalar]|[d Eq]].
      * refine (scalar_copy_roots w md os a ge c parent v rc pl (resume_frame_at site lf (lf_store lf)) (lc_callers l)
          m (lc_fuel l) out t Live Program Ready Origins Member Plan Ctx Control' Empty _ Frame Current
          (conj New (conj Local (conj Map Scalar)))).
        refine (recover_roots w md c l site out m v entry parent pl rc ls K ro arrays [] 0 Keep
          Homes Plan Ctx Framed Frame Chain Size Saved World Scan Lock _ (at_cut w md c next _ _ _ Empty)).
        intros n Class _. rewrite Res. exact (Separate n Class).
      * subst dest. destruct Writes as (off & mid & Low & Good & Read & Bytes & Old & Temp & Payload & Away).
        set (z := set_reg S64 RCX lw v).
        assert (Word : get_reg S64 RCX z = lw) by (unfold z; rewrite get_set_reg_same by easy; exact LW).
        assert (Before : frame rc parent z).
        { destruct Frame as (BP & SP & TP & Rest & Words). split; [exact BP|]. split; [exact SP|]. split; [exact TP|].
          split; [intros r CS Miss; destruct r; now apply Rest|exact Words]. }
        assert (Roots : resident_with [d] w md c next z).
        { refine (recover_roots w md c l site out m z entry parent pl rc ls K ro arrays [d] 0 Keep
            _ Plan Ctx Framed Before (chain_above _ _ _ _ _ _ z Chain ltac:(intros; reflexivity)) (SelectRest.waiting_bytes w md K m ro v z (lc_callers l) ls eq_refl ltac:(intros; now split) Size) _ _ _ Lock _ _).
          - split; [exact (proj1 Homes)|]. intros p r A B C y n b obj root D E F G i I.
            eapply home_change; [exact (proj2 Homes p r A B C y n b obj root D E F G i I)|reflexivity|auto|auto|auto|intros; now split].
          - intros p q Slot. eapply home_change; [exact (Saved _ _ Slot)|reflexivity|auto|auto|auto|intros; now split].
          - exact (retained_change _ _ _ _ _ z _ _ _ Ready World eq_refl ltac:(intros; now split)).
          - exact (SelectMapLocal.same_words _ _ _ _ v z eq_refl eq_refl Scan).
          - intros n Class Other. rewrite Res. exact Other.
          - intro Active. split; [exact Active|]. eexists. split; [exact Read|]. rewrite Word.
            eapply home_change; [exact Root|reflexivity|auto|auto|auto|intros; now split]. }
        refine (pointer_roots w md os a ge c next z t d parent off pl rc v mid _ Temp Ready Control' Empty Roots Plan Ctx Current Low
          Frame Good eq_refl eq_refl Local _ Map Origins Program Member Away Payload _); [|now rewrite Word|].
        { unfold SelectLocalState.live,SelectLocalState.uninstalled_at,SelectLocalState.installed_at in *. exact Live. }
        intros n y k e R L. apply (Old e k). rewrite <- L. now apply (LocatedLive.lower_read _ _ _ y).
Qed.

Theorem resume_generic {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge (route:routing a) c l site xs o m v entry parent pl rc
    ls K ro arrays dest inner body pc exc retok finish (after : function_call -> lconfig -> nat -> machine -> Prop) :
  let lo := layout_of md in let base := call_machine c in let lf := lc_frame l in let f := lf_fn lf in let pm := lo_place lo f in
  let fresh := mkLConfig (with_store lf (refresh (lf_store lf) v)) (lc_callers l) (lc_mem l) (lc_fuel l) in
  let lines := copy_lines rc dest exc retok finish in let last := (pc + length lines)%nat in
  program_ok md ge -> ready w md c -> open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  frame_ready l -> (forall st, let next := resume_at l site m st in
    SelectLocalState.live w md c next v /\ local_roots w md c next v K ro) -> SelectImport.indirect_site ge (config_of lo l) site ->
  map_option (arg_x ge (view pm (lf_store lf))) (site_args site) = Some xs ->
  (if is_free_name (site_name site) then SelectFreeLocated.success ge l site xs m /\ fn_ret (call_function inner) = RVoid
   else LinkedIR.accepted OutsideStep ge site xs (lc_mem l) o m) ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> SelectImportLane.dynamic_home pm rc dest -> site_result site = SelectImportLane.binding_of rc dest ->
  active_frame w md os a c parent fresh v -> backed c v -> chain md base (lc_callers l) parent v ls ->
  waiting_all w md K m ro v (lc_callers l) ls ->
  typed (projection md (waiting_calls l site) (frame_link rc parent :: ls) base entry) w K m ro v ->
  retained_world w md c m v K ro arrays -> origin_links w rt -> SelectMap.mapped_slots w base K m v ->
  lock_state w (bytes v) (tls base) = released -> tls (call_machine inner) = tls base ->
  Z.land (get_reg S8 RAX v) 1 = 0 -> library_payload w K m ro inner v (site_result site) body o -> unique_labels (output_lines os) = true ->
  placed_at (output_lines os) pc lines -> (forall i, (pc <= i < last)%nat -> cuts os md i = false) ->
  (forall st t, let next := resume_at l site m st in open_reached LinkedIR.E_boundary md ge c next -> open_replay LinkedIR.E_boundary md ge c next ->
    frame_ready next -> backed c t -> active_frame w md os a c parent next t ->
    resident w md c next t /\ SelectLocalState.live w md c next t ->
    run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md) after c (cuts os md last) next last t) ->
  run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md) after c (cuts os md pc) l pc v.
Proof.
  intros lo base lf f pm fresh lines last Program Ready Reach Replay Control Objects Site Args Safe Plan Ctx Framed Home Res
    State Back Chain Size Saved Heap Origins Scan Lock TLS Clear Payload Unique Here Inside End.
  pose proof Program as (V & Plain & Reads & Env).
  assert (Member : In (IFunc f) md).
  { destruct (open_reached_live _ _ _ _ _ _ V Plain Reads Env Ready Reach) as (state & Inv & _).
    unfold f,lf. inversion Inv; assumption. }
  refine (resume_copy w md os a ge route c l site o m v entry parent pl rc ls K ro arrays dest inner body pc exc retok finish after Program Ready Member Control Objects Plan Ctx Framed Home Res State Back Chain Size Saved Heap Origins Scan Lock TLS Clear Payload Unique Here Inside _).
  intros x cap out next Void Result Copy.
  assert (Run : let next := resume_at l site m out in
    open_lstep OutsideStep ge lo l next /\ open_lstep LinkedIR.E_boundary ge lo l next /\
    open_replay LinkedIR.E_boundary md ge c next /\
    forall n, LocatedNeed.needed f (lf_at (lc_frame next)) n -> In (n,P) (function_temps f) ->
      ~ In n (result_names (site_result site)) -> LocatedNeed.needed f (lf_at lf) n /\
      read_temp pm out n P = read_temp pm (lf_store lf) n P).
  { destruct (is_free_name (site_name site)) eqn:Free.
    - destruct Safe as [Success Sig].
      destruct (Void Sig) as [-> ->]. exact (SelectFreeLocated.replay w md ge c l site xs m v out Program Ready Reach Replay Site Args Success Copy).
    - assert (Open : open_site ge (config_of lo l) site) by (right; apply SelectImport.ordinary_site; now split).
      pose proof (LinkedIR.packet_ok _ _ _ _ (proj2 Safe (conj (proj1 Replay) (proj1 (proj2 Replay))))) as Packet.
      pose proof (copied_import md ge l site xs m v x cap out o Open Args Safe Packet Result Copy) as Move.
      destruct (open_replay_import _ _ _ _ _ _ _ _ _ _ V Plain Reads Env Ready Replay Move Safe) as (Actual & Step & After).
      split; [exact Actual|]. split; [exact Step|]. split; [exact After|].
      exact (proj2 (import_pointer _ _ _ _ _ _ _ _ V Plain Reads Env Ready Reach Open Step)). }
  destruct Run as (Actual & Step & After & Keep).
  split; [exact (import_cut _ _ _ _ _ _ site out m Program Ready Reach (SelectFreeLocated.invocation _ _ _ _ Site))|].
  split; [intros n A B C; exact (proj2 (Keep n A B C))|].
  intros t Control' Map Current Roots. exists next. split; [now apply rt_step|].
  apply (End out t); try assumption.
  + destruct Reach as (fuel & init & first & Neg & Start & Path). exists fuel,init,first. split; [exact Neg|].
    split; [exact Start|eapply rt_trans; [exact Path|now apply rt_step]].
Qed.
