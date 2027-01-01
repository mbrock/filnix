(** When another file returns a pointer, the caller still needs to
    save its [[lower]]. We show that the caller can take it from RCX
    just as it would after a call within the file. *)

From Stdlib Require Import String List ZArith Lia Relations.
From Nanofil Require Import Maps Syntax Values Semantics ExternalMachine.
From Backend Require Import SelectTerms Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64ProcedureLoop Amd64File Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located
  LocatedAllocation Gimso SelectRep SelectStack SelectCall SelectDriver SelectInv SelectRetained
  SelectProjection SelectMoves SelectResult SelectFragment OpenIR OpenLocated OpenReplay SelectImportLive
  SelectImportResult SelectImportRoots SelectImportLane SelectRelease Amd64Xmm SelectRouting.
From Backend Require SelectRuntime SelectFramed LocatedCuts LocatedNeed SelectStoreHeap.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

From Backend Require BufferedBase BufferedOrigin BufferedCut FixedSender BufferedRecovery RootRecovery BufferedMoves.
Section CallerMode.
Context {how : BufferedOrigin.binding}.

Theorem resume_fast {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) (route:routing a) ge c root l call xs o m v entry parent pl rc
    ls K ro arrays dest k pc pop :
  let lo := layout_of md in let base := call_machine c in let lf := lc_frame l in let f := lf_fn lf in let pm := lo_place lo f in
  let fresh := mkLConfig (with_store lf (refresh (lf_store lf) v)) (lc_callers l) (lc_mem l) (lc_fuel l) in
  balance w true c (lc_frame l) (lc_callers l) m ->
  FixedSender.ready w md c how -> BufferedBase.anchor w md os a how c root v ->
  program_ok md ge -> BufferedBase.setup w md c root -> open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  returns_outside a c /\ BufferedBase.support w md os a route c -> (exists start, label_pc (output_lines os) (call_label c) = Some start) ->
  frame_ready l -> (forall st, let next := resume_at l call m st in
    SelectLocalState.live w md c next v /\ local_roots w md c next v K ro) -> open_site ge (config_of lo l) call ->
  map_option (arg_x ge (view pm (lf_store lf))) (site_args call) = Some xs -> LinkedIR.accepted OutsideStep ge call xs (lc_mem l) o m ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> dynamic_home pm rc dest -> site_result call = binding_of rc dest ->
  0 <= pop <= stack_slack - 16 -> (forall h, active_frame w md os a root parent fresh (released pop h v)) ->
  FixedSender.backed c v -> chain md (call_machine root) (lc_callers l) parent v ls ->
  waiting_all w md K m ro v (lc_callers l) ls ->
  SelectRuntime.typed (projection md (waiting_calls l call) (frame_link rc parent :: ls) base entry) w K m ro v ->
  SelectFramed.retained_world w md c m v K ro arrays -> SelectMap.mapped_slots w base K m v ->
  SelectRuntime.lock_state w (bytes v) (tls base) = SelectRuntime.released ->
  SelectRuntime.origin_links w rt -> caller_registers m v K ro (type_of rc dest) k o ->
  (forall p, o = Ret (WPtr p) -> SelectRuntime.home_lower w K m ro v (get_reg S64 RCX v) (ptr_cap p)) ->
  resume_suffix md os pc -> (forall st, let next := resume_at l call m st in
    channel_window md os (lc_frame next) (lc_callers l) rc (channels_of dest) pop pc /\ exists x, site os md x next pc) ->
  exists next, lc_mem next = m /\ open_lstep OutsideStep ge lo l next /\ (exists x, site os md x next pc) /\
    BufferedBase.current w md os a how ge (BufferedBase.support w md os a route)
    (match dest with General (Pair d) => [d] | _ => [] end) c root next pc v.
Proof.
  intros lo base lf f pm fresh Reserved Facts Anchor Program Ready Reach Replay Outside Origin Control Objects Site Args Safe Plan Ctx Framed Home Res
    Room States Back Chain Size Saved Heap Scan Lock Origins Regs Root Suffix Window.
  rename v into raw. set (v := released pop (fun _ => false) raw).
  pose proof (States (fun _ => false)) as State. fold v in State.
  pose proof Program as (V & PlainOK & Reads & Env).
  pose proof (BufferedBase.public _ _ _ _ Ready) as Public.
  pose proof (BufferedBase.member _ _ _ Public) as Fn.
  assert (Member : In (IFunc f) md).
  { destruct (RootRecovery.open_reached_live _ _ _ _ _ V PlainOK Reads Env Fn Reach) as (state & Inv & _).
    unfold f,lf. inversion Inv; assumption. }
  destruct (here _ _ _ _ _ _ _ _ State) as (q & r & A & B & Body).
  change (Abi.lower_function (Abi.module_symbols md) f = Some q) in A. rewrite Plan in A. injection A as <-.
  change (allocated_context (Abi.module_symbols md) f pl = Some r) in B. rewrite Ctx in B. injection B as <-.
  pose proof (body_frame _ _ _ _ _ Body) as Frame. pose proof (bounds_at _ _ _ _ _ _ _ _ State) as Bounds.
  assert (Slots : forall d k off, In (d,k) (pm_temps pm) -> occupies pm d k (HSlot off) -> slot_ok rc parent v off).
  { intros d kind off Class At. assert (Eq : pm = allocated_placement f pl rc).
    { change (function_placement (Abi.module_symbols md) f = allocated_placement f pl rc). unfold function_placement. now rewrite Plan,Ctx. }
    rewrite Eq in Class,At. exact (slots _ _ _ _ _ _ _ _ State pl rc d kind off Plan Ctx Class At). }
  pose proof (LinkedIR.packet_ok _ _ _ _ (proj2 Safe (conj (proj1 Replay) (proj1 (proj2 Replay))))) as Packet.
  assert (Returned : caller_registers m v K ro (type_of rc dest) k o).
  { unfold v,released. destruct (pop >? 0); [|exact Regs].
    destruct dest as [[[d|]|d]|[|] d|]; try contradiction; cbn [type_of lane_class result_type destination_type] in Regs |- *; try destruct (temp_is_w rc d);
      destruct o as [[x|p|]| | | | | | | |]; try exact Regs.
    all: destruct Regs as [(Clear & Addr & Low)|Bad]; [left; split; [exact Clear|split; [exact Addr|]]|now right];
      eapply (SelectStoreHeap.lower_same _ m _ raw); [reflexivity|reflexivity|intros; reflexivity|exact Low]. }
  change (body (function_placement (Abi.module_symbols md) f) rc parent (refresh (lf_store lf) raw) v) in Body.
  replace (refresh (lf_store lf) raw) with (refresh (lf_store lf) v) in Body by
    (unfold v,released; destruct (pop >? 0); reflexivity).
  assert (Place : home_of pm rc dest) by (destruct dest as [|[|] d|]; contradiction || exact Home).
  destruct (bind_packet (LinkedIR.accepted OutsideStep) md ge l call xs m v Site Args o root parent pl rc dest K ro k Safe V Member Plan Ctx
    Bounds Body Slots Place Res Packet Returned) as (st & Move & Pending).
  destruct (RootRecovery.open_replay_import _ _ _ _ _ _ _ _ _ V PlainOK Reads Env Fn Replay Move Safe) as (Actual & Step & After).
  destruct (Window st) as [Win Point]. set (next := resume_at l call m st) in *.
  destruct (Objects st) as [Live LocalRoots].
  pose proof (RootRecovery.import_cut _ _ _ _ _ call st m Program Fn Reach (proj2 (site_instruction _ _ _ Site))) as Empty.
  pose proof (proj2 (RootRecovery.import_pointer _ _ _ _ _ _ _ V PlainOK Reads Env Fn Reach Site Step)) as Keep.
  assert (Control' : frame_ready next).
  { destruct Control as (_ & Locals & Fuel & _). split; [reflexivity|]. split; [exact Locals|]. split; [exact Fuel|intros; discriminate]. }
  assert (World : retained_on w md c next raw K ro arrays).
  { destruct Heap as (cfg & Eq & Heap). destruct Heap. rewrite Eq in *. constructor; assumption. }
  assert (Restore : forall t, active md parent next t -> mapped t = mapped v -> local_bytes parent v t ->
    active_frame w md os a root parent next t).
  { intros t New Map Local.
    destruct (BufferedBase.limits _ _ _ Public) as (_ & Apart & _).
    destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Lim & TLS).
    destruct (BufferedBase.private_root _ _ _ _ Ready) as (Less & _ & Thread & Limit & _).
    eapply keep_frame_metadata; [|lia|exact State|exact New|reflexivity|exact Map|reflexivity|exact Local].
    apply (private_metadata_by _ _ _ _ _ (BufferedBase.preserve _ _ _ Public)).
    exact (outer_change c parent v t ltac:(unfold within;lia) Map Local). }
  assert (RegEq : forall h z r, r <> RSP -> get_reg z r (released pop h raw) = get_reg z r v).
  { intros. unfold v. now rewrite !released_reg. }
  assert (GoodAt : forall s off h, slot_ok rc s v off -> slot_ok rc s (released pop h raw) off).
  { unfold v,released. destruct (pop >? 0); intros s off h G; destruct G; constructor; assumption. }
  assert (FrameAt : forall s h, frame rc s v -> frame rc s (released pop h raw)).
  { unfold v,released. destruct (pop >? 0); auto. }
  assert (LaneRoots : forall d, dest = Lane DoubleLane d -> resident w md c next raw).
  { intros d Eq. subst dest. destruct Home as (Temp & Wide & Home).
    refine (BufferedRecovery.recover_roots w md c root l call st m raw entry parent pl rc ls K ro arrays [] pop (BufferedBase.private_root _ _ _ _ Ready) (fun n A B C => proj2 (Keep n A B C))
      LocalRoots Plan Ctx Framed Frame Chain Size Saved World Scan Lock _ (at_cut _ _ _ _ _ _ _ Empty)).
    intros n Class _. rewrite Res. intros [Eq|[]]. subst n.
    unfold pm,lo,layout_of in Temp. rewrite LocatedNeed.allocated_inventory in Temp.
    discriminate (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ V Member) Temp Class). }
  exists next. split; [reflexivity|]. split; [exact Actual|]. split; [exact Point|]. constructor; try assumption.
  - destruct Reach as (fuel & init & first & Neg & Start & Path). exists fuel,init,first. split; [exact Neg|].
    split; [exact Start|eapply rt_trans; [exact Path|now apply rt_step]].
  - intros _. exact Control'.
  - destruct dest as [[d|d]|[|] d|]; try contradiction.
    + right. split; [exact Suffix|]. split; [exact Control'|]. exists rc,(General (Plain d)),pop. split; [exact Room|]. split; [exact Win|].
      destruct Pending as [P|(n & e & -> & Clear & Dest & At & Good & Cell & Write)].
      * left. intro h. destruct d as [d|].
        -- destruct P as (Clear & r & Reg & Write). split; [now rewrite RegEq by easy|]. exists r. split; [exact Reg|].
           intro g. exists parent. apply Restore; [|unfold v,released; destruct (pop >? 0); reflexivity|intros p Away; unfold v,released; destruct (pop >? 0); reflexivity].
           destruct (Write g) as (p & q & Plan' & Ctx' & [Homes F]). exists p,q. split; [exact Plan'|]. split; [exact Ctx'|].
           unfold v,released in Homes,F |- *. destruct (pop >? 0); constructor; assumption.
        -- destruct P as [Clear Write]. split; [now rewrite RegEq by easy|]. intro g. exists parent.
           apply Restore; [|unfold v,released; destruct (pop >? 0); reflexivity|intros p Away; unfold v,released; destruct (pop >? 0); reflexivity].
           destruct (Write g) as (p & q & Plan' & Ctx' & [Homes F]). exists p,q. split; [exact Plan'|]. split; [exact Ctx'|].
           unfold v,released in Homes,F |- *. destruct (pop >? 0); constructor; assumption.
      * right. split; [exact Empty|]. exists n,pl,parent,e. split; [reflexivity|]. split; [exact Plan|]. split; [exact Ctx|].
        split; [exact Dest|]. split; [exact At|]. split.
        { destruct Home as [(r & Get & _)|(i & _ & Slot & Place' & Temp)]; [congruence|].
          rewrite At in Slot. injection Slot as <-. eexists. exact (conj Temp Place'). }
        split; [exact Cell|]. split; [exact Bounds|].
        intro h. split; [now rewrite RegEq by easy|]. split; [now apply FrameAt|]. split; [now apply GoodAt|]. intro g.
        apply Restore.
        -- destruct (Write g) as (p & q & Plan' & Ctx' & [Homes F]). exists p,q. split; [exact Plan'|]. split; [exact Ctx'|].
           unfold v,released in Homes,F |- *. destruct (pop >? 0); constructor; assumption.
        -- unfold v,released. destruct (pop >? 0); reflexivity.
        -- pose proof (private_slot _ _ _ _ (get_reg S64 RDX v) Good Frame) as Local.
           unfold v,released in Local |- *. destruct (pop >? 0); exact Local.
    + refine (resuming_pointer w md os a root next pc raw d rc pop Suffix Control' Room
        Empty Win (ex_intro _ pl (conj Plan Ctx)) _).
      split; [destruct Home as [(r & i & _ & _ & _ & _ & _ & T)|(e & i & _ & _ & _ & _ & _ & _ & _ & T)]; exact T|].
      destruct Pending as [_ [(Clear & s & r & off & Bound & Reg & Wide & Slot & Good & Before & Write)|
        (e & off & Clear & Dest & At & Slot & Low & Good & Ok & Cell & Write)]].
      * left. intro h. split; [now rewrite RegEq by easy|]. exists s,r,off. split; [exact Bound|]. split; [exact Reg|]. split; [exact Wide|].
        split; [exact Slot|]. split; [now apply GoodAt|]. split; [now apply FrameAt|]. intro g. destruct (Write g) as [-> [Low Active]].
        split; [apply Restore|exact Low].
        -- destruct Active as (p & q & Plan' & Ctx' & [Homes F]). exists p,q. split; [exact Plan'|]. split; [exact Ctx'|].
           unfold v,released in Homes,F |- *. destruct (pop >? 0); constructor; assumption.
        -- unfold v,released. destruct (pop >? 0); reflexivity.
        -- pose proof (private_slot _ _ _ _ (get_reg S64 RCX v) Good Frame) as Local.
           unfold v,released in Local |- *. destruct (pop >? 0); exact Local.
      * right. exists parent,e,off. split; [exact Dest|]. split; [exact At|]. split; [exact Slot|]. split; [exact Low|].
        split; [destruct Home as [(r & i & Get & _)|(i & j & _ & Slot' & Place' & _)]; [congruence|rewrite At in Slot'; now injection Slot' as <-]|].
        split; [exact Cell|]. split; [exact Bounds|]. intro h. split; [now rewrite RegEq by easy|]. split; [now apply FrameAt|].
        split; [now apply GoodAt|]. split; [now apply GoodAt|]. intro g. apply Restore.
        -- destruct (Write g) as (p & q & Plan' & Ctx' & [Homes F]). exists p,q. split; [exact Plan'|]. split; [exact Ctx'|].
           unfold v,released in Homes,F |- *. destruct (pop >? 0); constructor; assumption.
        -- unfold v,released. destruct (pop >? 0); reflexivity.
        -- assert (Local : local_bytes parent v (install_pair parent e off g v)) by now apply pair_local with rc.
           unfold v,released in Local |- *. destruct (pop >? 0); exact Local.
    + specialize (LaneRoots d eq_refl). destruct Pending as [Clear Write]. destruct Home as (Temp & Wide & H).
      right. split; [exact Suffix|]. split; [exact Control'|]. exists rc,(Lane DoubleLane d),pop. split; [exact Room|]. split; [exact Win|].
      intros h t. split; [unfold t; now rewrite RegEq by easy|]. intro g.
      unfold rstore_key. destruct (nm_find d (rc_reg rc)) as [r|] eqn:Dest.
      * rewrite Wide. eexists. split.
        -- eapply decoded_move with (i:=IMov S64 (SReg RAX) (home_register r));
             [auto|destruct r; reflexivity|intros; discriminate|reflexivity].
        -- split; [unfold t,released; destruct (pop >? 0); exact Back|]. split.
           ++ exists parent. split; [|intros p Away; unfold t,released; destruct (pop >? 0); reflexivity].
              apply Restore; [|unfold t,v,released; destruct (pop >? 0); reflexivity|intros p Away; unfold t,v,released; destruct (pop >? 0); reflexivity].
              destruct (Write g) as (q & z & Low & Ctx' & [Homes F]). exists q,z. split; [exact Low|]. split; [exact Ctx'|].
              unfold t,v,released in Homes,F |- *. destruct (pop >? 0); constructor; assumption.
           ++ split.
              eapply RootRecovery.register_roots; [exact (BufferedBase.preserve _ _ _ Public)|exact LaneRoots|intros; discriminate| | |]; unfold t,released; destruct (pop >? 0),r; reflexivity.
              unfold SelectLocalState.live,SelectLocalState.uninstalled_at,SelectLocalState.installed_at in Live |- *.
              unfold t,released. destruct (pop >? 0),r; exact Live.
      * destruct Write as (e & At & Good & Cell & Write). unfold slot_store,with_slot. rewrite At.
        assert (Ok : slot_ok rc parent (extracted DoubleLane g t) e) by (pose proof (GoodAt parent e h Good) as G; destruct G; constructor; assumption).
        pose proof (FrameAt parent h Frame) as Before.
        eexists. split; [exact (save_slot a root lo next parent Bounds rc (extracted DoubleLane g t) e "rax" RAX eq_refl Ok (proj1 Before))|].
        split; [unfold t,released; destruct (pop >? 0); exact Back|].
        set (word := get_reg S64 RAX (extracted DoubleLane g t)).
        assert (Current : active_frame w md os a root parent next
          (set_bytes (write_at S64 (bytes t) (at_slot parent e) word) (extracted DoubleLane g t))).
        { apply Restore.
          - destruct (Write g) as (q & z & Low & Ctx' & [Homes F]). exists q,z. split; [exact Low|]. split; [exact Ctx'|].
            unfold word,t,v,released in Homes,F |- *. destruct (pop >? 0); constructor; assumption.
          - unfold t,v,released. destruct (pop >? 0); reflexivity.
          - pose proof (private_slot _ _ _ _ word Good Frame) as Local. unfold t,v,released in Local |- *. destruct (pop >? 0); exact Local. }
        split.
        { exists parent. split; [exact Current|]. pose proof (private_slot _ _ _ _ word Good Frame) as Local.
          unfold t,v,released in Local |- *. destruct (pop >? 0); exact Local. }
        eapply BufferedMoves.adapter_scalar_roots with (z:=word);
          [exact Live|exact Ready|exact Control'|exact Empty|exact LaneRoots|exact Plan|exact Ctx|exact Current|exact Frame|exact Good|exact Cell|
           | | | |exact Origins|exact Program|exact Member|destruct H as (i & Slot & Place'); rewrite At in Slot; injection Slot as <-; exists d,(lane_class DoubleLane); auto]; unfold t,v,released; destruct (pop >? 0); reflexivity.
  - destruct dest as [[d|d]|[|] d|]; try contradiction.
    3: exact (LaneRoots d eq_refl).
    + refine (BufferedRecovery.recover_roots w md c root l call st m raw entry parent pl rc ls K ro arrays [] pop (BufferedBase.private_root _ _ _ _ Ready) (fun n A B C => proj2 (Keep n A B C))
        LocalRoots Plan Ctx Framed Frame Chain Size Saved World Scan Lock _ (at_cut _ _ _ _ _ _ _ Empty)).
      intros n Class _. rewrite Res. destruct d as [d|]; [|easy]. intros [Eq|[]]. subst n.
      assert (Temp : In (d,if temp_is_w rc d then W else L) (pm_temps pm)) by
        (destruct Home as [(r & _ & _ & H)|(e & _ & _ & _ & H)]; exact H).
      unfold pm,lo,layout_of in Temp. rewrite LocatedNeed.allocated_inventory in Temp.
      pose proof (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ V Member) Temp Class).
      destruct (temp_is_w rc d); discriminate.
    + destruct Pending as [(cap & Ret & Read) _]. unfold v in Read. rewrite released_reg in Read by easy.
      refine (BufferedRecovery.recover_roots w md c root l call st m raw entry parent pl rc ls K ro arrays [d] pop (BufferedBase.private_root _ _ _ _ Ready) (fun n A B C => proj2 (Keep n A B C))
        LocalRoots Plan Ctx Framed Frame Chain Size Saved World Scan Lock _ _).
      * intros n Class Other. rewrite Res. exact Other.
      * intro Active. split; [exact Active|]. eexists. split; [exact Read|exact (Root _ Ret)].
Qed.
End CallerMode.
