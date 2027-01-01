(** A caller can expect a pointer even when the function in another
    file returns an integer. We show that the machine and the IR
    interpret the returned word in the same way. *)

From Stdlib Require Import List ZArith Lia Relations.
From Nanofil Require Import Syntax Semantics Single ExternalMachine.
From Backend Require Import SelectTerms Regs Amd64Word Amd64Memory Amd64Machine Amd64File Amd64Labels
  Amd64LoopGuard Amd64AuditCompiler Amd64StaticUsesLines Located LocatedAllocation SelectRep SelectStack
  SelectCall SelectDriver SelectRuntime SelectFramed SelectInv SelectRetained SelectProjection OpenIR
  OpenLocated OpenReplay SelectImportLive SelectImportResult SelectImportRoots SelectAdapterStep
  SelectAdapterCopy SelectAdapterRoots SelectIndirectLink SelectMoves SelectRouting.
From Backend Require LocatedLive LocatedNeed LocatedTyped SelectImport SelectFreeLocated IndirectCopy.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require BufferedBase BufferedFrame BufferedCopy BufferedMoves BufferedRecovery BufferedLane FixedSender RootRecovery PacketFreeReplay PacketTransfer ProviderLoan BufferEntry IndirectResume SelectRun.
Theorem resume_generic {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge (route:routing a) c root l site xs o m v entry parent pl rc
    ls K ro arrays dest inner body pc exc retok finish (after : function_call -> lconfig -> nat -> machine -> Prop) :
  let lo := layout_of md in let base := call_machine c in let lf := lc_frame l in let f := lf_fn lf in let pm := lo_place lo f in
  let fresh := mkLConfig (with_store lf (refresh (lf_store lf) v)) (lc_callers l) (lc_mem l) (lc_fuel l) in
  let lines := copy_lines rc dest exc retok finish in let last := (pc + length lines)%nat in
  program_ok md ge -> BufferedBase.setup w md c root -> open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  frame_ready l -> (forall st, let next := resume_at l site m st in
    SelectLocalState.live w md c next v /\ local_roots w md c next v K ro) -> SelectImport.indirect_site ge (config_of lo l) site ->
  map_option (arg_x ge (view pm (lf_store lf))) (site_args site) = Some xs ->
  (if is_free_name (site_name site) then SelectFreeLocated.success ge l site xs m /\ fn_ret (call_function inner) = RVoid
   else LinkedIR.accepted OutsideStep ge site xs (lc_mem l) o m) ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> SelectImportLane.dynamic_home pm rc dest -> site_result site = SelectImportLane.binding_of rc dest ->
  active_frame w md os a root parent fresh v -> FixedSender.backed c v -> chain md (call_machine root) (lc_callers l) parent v ls ->
  waiting_all w md K m ro v (lc_callers l) ls ->
  typed (projection md (waiting_calls l site) (frame_link rc parent :: ls) base entry) w K m ro v ->
  retained_world w md c m v K ro arrays -> origin_links w rt -> SelectMap.mapped_slots w base K m v ->
  lock_state w (bytes v) (tls base) = released -> tls (call_machine inner) = tls base ->
  Z.land (get_reg S8 RAX v) 1 = 0 -> library_payload w K m ro inner v (site_result site) body o -> unique_labels (output_lines os) = true ->
  placed_at (output_lines os) pc lines -> (forall i, (pc <= i < last)%nat -> cuts os md i = false) ->
  (forall st t, let next := resume_at l site m st in open_reached LinkedIR.E_boundary md ge c next -> open_replay LinkedIR.E_boundary md ge c next ->
    frame_ready next -> FixedSender.backed c t -> active_frame w md os a root parent next t ->
    (forall p, BufferedFrame.window c root p -> bytes t p = bytes v p) ->
    open_lstep OutsideStep ge lo l next ->
    resident w md c next t /\ SelectLocalState.live w md c next t ->
    run_by route (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo (cuts os md) after c (cuts os md last) next last t) ->
  run_by route (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo (cuts os md) after c (cuts os md pc) l pc v.
Proof.
  intros lo base lf f pm fresh lines last Program Ready Reach Replay Control Objects Site Args Safe Plan Ctx Framed Home Res
    State Back Chain Size Saved Heap Origins Scan Lock TLS Clear (Space & x & lw & cap & [Data Shadow] & Root & Value & Result)
    Unique Here Inside End.
  assert (Len : SelectImportLane.binding_of rc dest <> CVoid -> 8 <= get_reg S64 RDX v < 2^64).
  { rewrite <- Res. destruct (site_result site); easy. }
  pose proof Program as (V & Plain & Reads & Env).
  pose proof (BufferedBase.public _ _ _ _ Ready) as Public.
  pose proof (BufferedBase.member _ _ _ Public) as Fn.
  pose proof (BufferedBase.private_root _ _ _ _ Ready) as Loan.
  assert (Member : In (IFunc f) md).
  { destruct (RootRecovery.open_reached_live _ _ _ _ _ V Plain Reads Env Fn Reach) as (state & Inv & _).
    unfold f,lf. inversion Inv; assumption. }
  destruct (here _ _ _ _ _ _ _ _ State) as (q & r & A & B & Body).
  change (Abi.lower_function (Abi.module_symbols md) f = Some q) in A. rewrite Plan in A. injection A as <-.
  change (allocated_context (Abi.module_symbols md) f pl = Some r) in B. rewrite Ctx in B. injection B as <-.
  pose proof (body_frame _ _ _ _ _ Body) as Frame.
  rewrite TLS in Data,Shadow. assert (LW : wrap S64 lw = lw) by (rewrite <- Shadow; apply wrap_small,read_at_range).
  pose proof Loan as (Below & _ & Thread & Floor & _).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & Parent).
  assert (Bounds : SelectFragment.within (PacketTransfer.physical c) parent).
  { change (SelectFragment.within c parent). split; [lia|now rewrite Limit]. }
  assert (Mapped : backed (PacketTransfer.physical c) v).
  { unfold FixedSender.backed,BufferedOrigin.lent in Back. rewrite (proj1 Public) in Back. exact Back. }
  pose proof (BufferedBase.limits _ _ _ Public) as (_ & _ & _ & _ & CC & _).
  set (stop := fun i => orb (cuts os md i) (Nat.eqb i last)).
  assert (Short : (pc < last)%nat).
  { unfold last,lines,copy_lines. destruct (Abi.generic_result _). cbn [app length]. lia. }
  assert (NoCut : forall i, (pc <= i < last)%nat -> stop i = false).
  { intros i Range. unfold stop. rewrite Inside by assumption. apply Nat.eqb_neq. lia. }
  pose proof (ProviderLoan.transfer a route OutsideStep result ge lo c (cuts os md) after stop
    ltac:(intros j H; unfold stop in H; now apply Bool.orb_false_iff in H as [H _]) (stop pc) l pc v) as Lift.
  assert (AtStart : (if stop pc then cuts os md pc else false) = cuts os md pc) by
    (rewrite NoCut,Inside by lia; reflexivity).
  rewrite AtStart in Lift. apply Lift.
  refine (IndirectCopy.copy_result a (ProviderLoan.restricted a route) (PacketTransfer.physical c) ge stop
    (ProviderLoan.next a route OutsideStep result ge lo c (cuts os md) after) (fun _ => result c) md l lf x lw cap parent v rc pl dest pc exc retok finish
    Unique Here NoCut V Member Ctx CC Mapped Bounds
    (eq_trans Parent Thread) Framed (area _ _ _ _ _ _ _ _ State pl rc Plan Ctx)
    Body _ Home Clear Len _ LW Data Shadow _).
  - assert (Eq : pm = allocated_placement f pl rc).
    { change (function_placement (Abi.module_symbols md) f = allocated_placement f pl rc). unfold function_placement. now rewrite Plan,Ctx. }
    change (forall d k e, In (d,k) (pm_temps pm) -> occupies pm d k (HSlot e) -> slot_ok rc parent v e).
    rewrite Eq. intros. eapply (slots _ _ _ _ _ _ _ _ State pl rc); eassumption.
  - rewrite <- Data. apply wrap_small,read_at_range.
  - intros out t Copy Installed. rewrite <- Res in Copy.
    assert (Run : let next := resume_at l site m out in
      open_lstep OutsideStep ge lo l next /\ open_lstep LinkedIR.E_boundary ge lo l next /\
      open_replay LinkedIR.E_boundary md ge c next /\
      forall n, LocatedNeed.needed f (lf_at (lc_frame next)) n -> In (n,P) (function_temps f) ->
        ~ In n (result_names (site_result site)) -> LocatedNeed.needed f (lf_at lf) n /\
        read_temp pm out n P = read_temp pm (lf_store lf) n P).
    { destruct (is_free_name (site_name site)) eqn:Free.
      - destruct Safe as [Success Void]. rewrite Void in Value. destruct body; try contradiction.
        destruct Value as [-> [_ ->]]. exact (PacketFreeReplay.replay md ge c l site xs m v out Program Fn Reach Replay Site Args Success Copy).
      - assert (Open : open_site ge (config_of lo l) site) by (right; apply SelectImport.ordinary_site; now split).
        pose proof (LinkedIR.packet_ok _ _ _ _ (proj2 Safe (conj (proj1 Replay) (proj1 (proj2 Replay))))) as Packet.
        pose proof (IndirectResume.copied_import md ge l site xs m v x cap out o Open Args Safe Packet Result Copy) as Move.
        destruct (RootRecovery.open_replay_import _ _ _ _ _ _ _ _ _ V Plain Reads Env Fn Replay Move Safe) as (Actual & Step & After).
        split; [exact Actual|]. split; [exact Step|]. split; [exact After|].
        exact (proj2 (RootRecovery.import_pointer _ _ _ _ _ _ _ V Plain Reads Env Fn Reach Open Step)). }
    destruct Run as (Actual & Step & After & Keep).
    set (next := resume_at l site m out) in *. exists next. split; [now apply rt_step|].
    pose proof Installed as (New & Local & Map & Writes).
    assert (Current : active_frame w md os a root parent next t).
    { refine (BufferedLane.keep_private w md os a c root _ _ _ next t Ready State _ eq_refl Map eq_refl Local).
      exists pl,rc. exact (conj Plan (conj Ctx New)). }
    assert (Control' : frame_ready next).
    { destruct Control as (_ & Locals & Fuel & _). split; [reflexivity|]. split; [exact Locals|]. split; [exact Fuel|intros; discriminate]. }
    assert (Closed : stop last = true) by (unfold stop; now rewrite Nat.eqb_refl,Bool.orb_true_r).
    change (pc + length (IndirectCopy.copy_lines rc dest exc retok finish))%nat with last. rewrite Closed. apply as_tree,SelectRun.leaf.
    destruct (Objects out) as [Live Homes]. apply (End out t); try assumption.
    + destruct Reach as (fuel & init & first & Neg & Start & Path). exists fuel,init,first. split; [exact Neg|].
      split; [exact Start|eapply rt_trans; [exact Path|now apply rt_step]].
    + unfold FixedSender.backed. now rewrite Map.
    + intros p [Range _]. apply Local. right. left. lia.
    + pose proof (RootRecovery.import_cut _ _ _ _ _ site out m Program Fn Reach (SelectFreeLocated.invocation _ _ _ _ Site)) as Empty.
      assert (World : retained_on w md c next v K ro arrays).
      { destruct Heap as (cfg & Eq & Heap). destruct Heap. rewrite Eq in *. constructor; assumption. }
      destruct (copy_cases md parent v rc lf dest x cap lw out t V Member Home Installed) as [[Separate Scalar]|[d Eq]].
      * refine (BufferedCopy.scalar_copy_roots w md os a ge c root parent v rc pl (resume_frame_at site lf (lf_store lf)) (lc_callers l)
          m (lc_fuel l) out t Live Program Ready Origins Member Plan Ctx Control' Empty _ Frame Current
          (conj New (conj Local (conj Map Scalar)))).
        refine (BufferedRecovery.recover_roots w md c root l site out m v entry parent pl rc ls K ro arrays [] 0 Loan (fun n A B C => proj2 (Keep n A B C))
          Homes Plan Ctx Framed Frame Chain Size Saved World Scan Lock _ (at_cut _ _ _ _ _ _ _ Empty)).
        intros n Class _. rewrite Res. exact (Separate n Class).
      * subst dest. destruct Writes as (off & mid & Low & Good & Read & Bytes & Old & Temp & Payload & Away).
        set (z := set_reg S64 RCX lw v).
        assert (Word : get_reg S64 RCX z = lw) by (unfold z; rewrite get_set_reg_same by easy; exact LW).
        assert (Before : frame rc parent z).
        { destruct Frame as (BP & SP & TP & Rest & Words). split; [exact BP|]. split; [exact SP|]. split; [exact TP|].
          split; [intros r CS Miss; destruct r; now apply Rest|exact Words]. }
        assert (Roots : resident_with [d] w md c next z).
        { refine (BufferedRecovery.recover_roots w md c root l site out m z entry parent pl rc ls K ro arrays [d] 0 Loan (fun n A B C => proj2 (Keep n A B C))
            _ Plan Ctx Framed Before (chain_above _ _ _ _ _ _ z Chain ltac:(intros; reflexivity)) (SelectRest.waiting_bytes w md K m ro v z (lc_callers l) ls eq_refl ltac:(intros; now split) Size) _ _ _ Lock _ _).
          - split; [exact (proj1 Homes)|]. intros p r A B C y n b obj objroot D E F G i I.
            eapply home_change; [exact (proj2 Homes p r A B C y n b obj objroot D E F G i I)|reflexivity|auto|auto|auto|intros; now split].
          - intros p q Slot. eapply home_change; [exact (Saved _ _ Slot)|reflexivity|auto|auto|auto|intros; now split].
          - exact (retained_change_by _ _ _ _ _ z _ _ _ (BufferedBase.preserve _ _ _ Public) World eq_refl ltac:(intros; now split)).
          - exact (SelectMapLocal.same_words _ _ _ _ v z eq_refl eq_refl Scan).
          - intros n Class Other. rewrite Res. exact Other.
          - intro Active. split; [exact Active|]. eexists. split; [exact Read|]. rewrite Word.
            eapply home_change; [exact Root|reflexivity|auto|auto|auto|intros; now split]. }
        refine (BufferedMoves.adapter_pointer_roots w md os a ge c root next z t d parent off pl rc v mid _ Temp Ready Control' Empty Roots Plan Ctx Current Low
          Frame Good eq_refl eq_refl Local _ Map Origins Program Member Away Payload _); [|now rewrite Word|].
        { unfold SelectLocalState.live,SelectLocalState.uninstalled_at,SelectLocalState.installed_at in *. exact Live. }
        intros n y k e R L. apply (Old e k). rewrite <- L. now apply (LocatedLive.lower_read _ _ _ y).
Qed.
