(** The machine can stop between the two moves that install a pointer.
    We restore the caller’s [[root]] words as each move finishes. *)
From Stdlib Require Import String List Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps.
From Backend Require Import Asm Amd64Step Plan Layout Regs Amd64Memory Amd64Word Amd64Machine Amd64AllocatedHome Amd64Flow Amd64ProcedureLoop
  Amd64StaticUsesLines Amd64AuditCompiler Amd64Compiled Amd64File Located LocatedAllocation Gimso
  SelectLayout SelectFile SelectRep SelectFragment SelectEntry SelectCall SelectDriver
  SelectStack SelectReturn SelectMoves SelectReservation SelectRelease SelectMap SelectMapFlow SelectMapMove SelectMapLocal.
From Backend Require SelectMapOrigin SelectMapKeep SelectAuxPrivate SelectAuxRow.
From Backend Require Import SelectImportLane.
From Backend Require SelectSuspended SelectRuntime SelectHomes SelectInstall SelectWire SelectRetained SelectPoll LocatedNeed LocatedReplay SelectResult.
From Backend Require Import SelectLiveness SelectFlow SelectAdapterFrame.
From Backend Require SelectForwardWindow SelectForwardTrace SelectLocalState SelectLocalKeep SelectLocalHomes LocatedMemory.
From Backend Require Import SelectRouting Amd64Procedure Amd64LoopGuard.
From Backend Require SelectRun OpenLocated.
From Backend Require SelectBank SelectReleaseLocals SelectRest.
From Nanofil Require Identity.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require Import SelectInv.
From Backend Require RootSaved RootRecovery ColdOrigin PacketRoot ProviderRoot.

(** A normal return lets the caller advance past the call. We use
    the same outcome and memory for the IR step and the machine moves.
    The last move restores every live [[root]], including aliases of
    the pointer result. *)

From Stdlib Require Import String List ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance Single ExternalMachine.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64File Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation
  Gimso SelectRep SelectFile SelectFragment SelectStack SelectCall SelectDriver SelectInv SelectMoves SelectResult
  SelectRetained SelectProjection SelectInvoke OpenIR OpenLocated OpenReplay SelectImportLive SelectImportResult SelectImportRoots
  Amd64Xmm Amd64Asm SelectLanes SelectImportLane.
From Backend Require SelectRuntime SelectFramed SelectContext LocatedCuts LocatedNeed SelectLocalState.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require Import SelectImportResume SelectMapLocal.
From Backend Require RootRecovery PacketRoot ProviderRoot RootSaved ColdOrigin SelectLocalHomes SelectMap.
From Backend Require Import RootMoves.
Section Resume.
Context {result : FileCall.exit_contract}.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (c root : function_call).
Let lo := layout_of md.
Let base := call_machine c.
Definition resumed t parent next (dst : option target) last v := dst = None /\ last = next /\ (forall x, RootSaved.window c root x -> bytes v x = bytes t x) /\ PacketRoot.backed c v /\
  active_frame w md os a root parent next v /\ resident w md c next v /\ SelectLocalState.live w md c next v.

Theorem resume_import l site xs o m t entry parent pl rc ls K ro arrays dest k pc :
  let lf := lc_frame l in let f := lf_fn lf in let pm := lo_place lo f in
  let fresh := mkLConfig (with_store lf (refresh (lf_store lf) t)) (lc_callers l) (lc_mem l) (lc_fuel l) in
  program_ok md ge -> RootSaved.setup w md c root -> open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  frame_ready l -> (forall st, let next := resume_at l site m st in
    SelectLocalState.live w md c next t /\ local_roots w md c next t K ro) -> open_site ge (config_of lo l) site ->
  map_option (arg_x ge (view pm (lf_store lf))) (site_args site) = Some xs -> LinkedIR.accepted OutsideStep ge site xs (lc_mem l) o m ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> home_of pm rc dest -> site_result site = binding_of rc dest ->
  active_frame w md os a root parent fresh t -> PacketRoot.backed c t -> chain md (call_machine root) (lc_callers l) parent t ls ->
  waiting_all w md K m ro t (lc_callers l) ls ->
  SelectRuntime.typed (projection md (waiting_calls l site) (frame_link rc parent :: ls) base entry) w K m ro t ->
  SelectFramed.retained_world w md c m t K ro arrays -> SelectRuntime.origin_links w rt ->
  SelectMap.mapped_slots w base K m t -> SelectRuntime.lock_state w (bytes t) (tls base) = SelectRuntime.released ->
  caller_registers m t K ro (type_of rc dest) k o ->
  (forall p, o = Ret (WPtr p) -> SelectRuntime.home_lower w K m ro t (get_reg S64 RCX t) (ptr_cap p)) ->
  exists st, let next := resume_at l site m st in
    open_lstep OutsideStep ge lo l next /\ open_reached LinkedIR.E_boundary md ge c next /\ open_replay LinkedIR.E_boundary md ge c next /\
    frame_ready next /\ fragment result a root ge lo (resumed t parent next)
      (rfast_result rc Registers (channels_of dest)) pc next t.
Proof.
  intros lf f pm fresh Program Ready Reach Replay Control Locals Site Args Safe Plan Ctx Framed Home Res State Back Chain Size Saved Heap Origins Scan Lock Regs Root.
  pose proof (RootSaved.ready _ _ _ _ Ready) as G. pose proof (proj1 (PacketRoot.Generic.initial_call _ _ _ G)) as Fn.
  pose proof Program as (V & PlainOK & Reads & Env).
  assert (Member : In (IFunc f) md).
  { destruct (RootRecovery.open_reached_live _ _ _ _ _ V PlainOK Reads Env Fn Reach) as (state & Inv & _).
    unfold f,lf. inversion Inv; assumption. }
  destruct (here _ _ _ _ _ _ _ _ State) as (q & r & A & B & Body).
  change (Abi.lower_function (Abi.module_symbols md) f = Some q) in A. rewrite Plan in A. injection A as <-.
  change (allocated_context (Abi.module_symbols md) f pl = Some r) in B. rewrite Ctx in B. injection B as <-.
  assert (Slots : forall d k off, In (d,k) (pm_temps pm) -> occupies pm d k (HSlot off) -> slot_ok rc parent t off).
  { intros d kind off Class At. assert (Eq : pm = allocated_placement f pl rc).
    { change (function_placement (Abi.module_symbols md) f = allocated_placement f pl rc). unfold function_placement. now rewrite Plan,Ctx. }
    rewrite Eq in Class,At. exact (SelectInv.slots _ _ _ _ _ _ _ _ State pl rc d kind off Plan Ctx Class At). }
  pose proof (LinkedIR.packet_ok _ _ _ _ (proj2 Safe (conj (proj1 Replay) (proj1 (proj2 Replay))))) as Packet.
  destruct (bind_packet (LinkedIR.accepted OutsideStep) md ge l site xs m t Site Args o root parent pl rc dest K ro k Safe V Member Plan Ctx
    (bounds_at _ _ _ _ _ _ _ _ State) Body Slots Home Res Packet Regs) as (st & Move & Pending).
  destruct (RootRecovery.open_replay_import _ _ _ _ _ _ _ _ _ V PlainOK Reads Env Fn Replay Move Safe) as (Actual & Step & After).
  set (next := resume_at l site m st) in *.
  pose proof (RootRecovery.import_cut _ _ _ _ _ site st m Program Fn Reach (proj2 (site_instruction _ _ _ Site))) as Empty. fold next in Empty.
  pose proof (proj2 (RootRecovery.import_pointer _ _ _ _ _ _ _ V PlainOK Reads Env Fn Reach Site Step)) as Keep.
  assert (Control' : frame_ready next).
  { destruct Control as (_ & Names & Fuel & _). split; [reflexivity|]. split; [exact Names|]. split; [exact Fuel|intros; discriminate]. }
  exists st. split; [exact Actual|]. split.
  { destruct Reach as (fuel & init & first & Neg & Start & Path). exists fuel,init,first. split; [exact Neg|].
    split; [exact Start|eapply rt_trans; [exact Path|now apply rt_step]]. }
  split; [exact After|].
  split; [exact Control'|].
  assert (World : retained_on w md c next t K ro arrays).
  { destruct Heap as (last & Eq & Heap). destruct Heap. rewrite Eq in *. constructor; assumption. }
  pose proof (body_frame _ _ _ _ _ Body) as Frame.
  pose proof (bounds_at _ _ _ _ _ _ _ _ State) as Bounds.
  destruct (Locals st) as [Live Homes].
  assert (Registers : forall v, bytes v = bytes t -> get_reg S64 RBP v = get_reg S64 RBP t -> SelectLocalState.live w md c next v).
  { intros v Bytes BP. unfold SelectLocalState.live,SelectLocalState.uninstalled_at,SelectLocalState.installed_at.
    cbn zeta. rewrite BP,Bytes. exact Live. }
  assert (Older : forall v, local_bytes parent t v -> forall x, RootSaved.window c root x -> bytes v x = bytes t x).
  { intros v Same x [Lo _]. pose proof (proj1 Bounds). apply Same. lia. }
  assert (KeepFrame : forall before v, active_frame w md os a root parent before t -> active md parent next v ->
    lc_callers next = lc_callers before -> mapped v = mapped t -> lf_fn (lc_frame next) = lf_fn (lc_frame before) ->
    local_bytes parent t v -> active_frame w md os a root parent next v).
  { intros before v Old Active CS Map FnEq Bytes.
    destruct (RootSaved.limits _ _ _ _ Ready) as (_ & Apart & _).
    destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Lim & TLS).
    pose proof (ProviderRoot.below _ _ (RootSaved.root _ _ _ _ Ready)).
    destruct (RootSaved.root _ _ _ _ Ready) as (_ & (_ & _ & _ & _ & Thread & Limit & _) & _).
    eapply keep_frame_metadata; [|lia|exact Old|exact Active|exact CS|exact Map|exact FnEq|exact Bytes].
    apply (private_metadata_by _ _ _ _ _ (ColdOrigin.source_preservation w md c (proj2 (ColdOrigin.source_entry _ _ _) (or_intror G)))).
    exact (outer_change c parent t v ltac:(unfold within;lia) Map Bytes). }
  destruct dest as [[d|d]|p d|]; cbn [home_of binding_of] in Home,Res; try contradiction.
  - assert (Roots : resident w md c next t).
    { refine (RootRecovery.recover_roots w md c root l site st m t entry parent pl rc ls K ro arrays [] 0 (RootSaved.root _ _ _ _ Ready) (fun n A B C => proj2 (Keep n A B C)) Homes Plan Ctx
        Framed Frame Chain Size Saved World Scan Lock _ (at_cut _ _ _ _ _ _ _ Empty)).
      intros n Class _. rewrite Res. destruct d as [d|]; [|easy]. intros [Eq|[]]. subst n.
      assert (Temp : In (d,if temp_is_w rc d then W else L) (pm_temps pm)) by
        (destruct Home as [(r & _ & _ & A)|(e & _ & _ & _ & A)]; exact A).
      unfold pm,lo,layout_of in Temp. rewrite LocatedNeed.allocated_inventory in Temp.
      pose proof (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ V Member) Temp Class).
      destruct (temp_is_w rc d); discriminate. }
    destruct Pending as [Pending|(n & e & -> & Clear & Dest & At & Good & Cell & Write)].
    2: { eapply conclude; [refine (resume_spilled a root ge lo pc t rc n next parent e
           (fun v => exists h, v = install_slot parent e h t) Clear Bounds Frame Dest At Good _); intro h; now exists h|].
         intros dst last v (-> & -> & h & ->).
         assert (Current : active_frame w md os a root parent next (install_slot parent e h t)).
         { eapply KeepFrame; [exact State|exact (Write h)|reflexivity|reflexivity|reflexivity|].
           exact (private_slot _ _ _ _ (get_reg S64 RDX t) Good Frame). }
         split; [reflexivity|]. split; [reflexivity|]. split; [apply Older;exact (private_slot _ _ _ _ (get_reg S64 RDX t) Good Frame)|]. split; [exact Back|]. split; [exact Current|].
         eapply adapter_scalar_roots with (z:=get_reg S64 RDX t); [exact Live|exact Ready|exact Control'|exact Empty|exact Roots|exact Plan|exact Ctx|exact Current|
           exact Frame|exact Good|exact Cell|reflexivity|reflexivity|reflexivity|reflexivity|exact Origins|exact Program|exact Member|].
         destruct Home as [(r & Get & _)|(i & _ & Slot & Place & Temp)]; [congruence|].
         rewrite At in Slot. injection Slot as <-. exists n,(if temp_is_w rc n then W else L). auto. }
    eapply conclude; [exact (resume_register _ a root ge lo pc t rc d next Pending)|].
    intros dst last v (-> & -> & Active & Bytes & Map & BP). split; [reflexivity|]. split; [reflexivity|].
    split; [intros;now rewrite Bytes|]. split; [unfold PacketRoot.backed; rewrite Map; exact Back|]. split.
    + eapply KeepFrame; [exact State|exact Active|reflexivity|exact Map|reflexivity|intros p Away; now rewrite Bytes].
    + split; [|exact (Registers _ Bytes BP)]. eapply RootRecovery.register_roots; [apply ColdOrigin.source_preservation,ColdOrigin.source_entry;now right|exact Roots|intros; discriminate|exact Bytes|exact Map|exact BP].
  - destruct Pending as [(cap & Ret & Read) Pending].
    assert (Temp : In (d,P) (pm_temps pm)) by
      (destruct Home as [(r & i & _ & _ & _ & _ & _ & T)|(e & i & _ & _ & _ & _ & _ & _ & _ & T)]; exact T).
    assert (Roots : resident_with [d] w md c next t).
    { refine (RootRecovery.recover_roots w md c root l site st m t entry parent pl rc ls K ro arrays [d] 0 (RootSaved.root _ _ _ _ Ready) (fun n A B C => proj2 (Keep n A B C)) Homes Plan Ctx
        Framed Frame Chain Size Saved World Scan Lock _ _).
      - intros n Class Old. rewrite Res. exact Old.
      - intro Active. split; [exact Active|]. eexists. split; [exact Read|exact (Root _ Ret)]. }
    destruct Pending as [Pending|(e & off & Clear & Dest & At & Slot & Low & Good & Ok & Cell & Write)].
    2: { eapply conclude; [refine (resume_spilled_pointer a root ge lo pc t rc d next parent e off
           (fun v => exists h, v = install_pair parent e off h t) Clear Bounds Frame Dest At Good Slot Ok _); intro h; now exists h|].
         intros dst last v (-> & -> & h & ->).
         pose proof (pair_local _ _ _ _ _ h Frame Good Ok) as Local.
         assert (Current : active_frame w md os a root parent next (install_pair parent e off h t)).
         { eapply KeepFrame; [exact State|exact (Write h)|reflexivity|reflexivity|reflexivity|exact Local]. }
         split; [reflexivity|]. split; [reflexivity|]. split; [exact (Older _ Local)|]. split; [exact Back|]. split; [exact Current|].
         eapply adapter_pointer_roots with (mid:=install_slot parent e h t); [exact Live|exact Temp|exact Ready|exact Control'|exact Empty|exact Roots|
           exact Plan|exact Ctx|exact Current|exact Low|exact Frame|exact Ok|reflexivity|reflexivity|exact Local|reflexivity|reflexivity|
           exact Origins|exact Program|exact Member| | |].
         { intros i Al Away. refine (spill_other parent t e (get_reg S64 RDX t) i _ Al (slot_align _ _ _ _ Good)).
           destruct Home as [(r & j & Get & _)|(i' & j & _ & Slot' & Place & _)]; [congruence|].
           rewrite At in Slot'. injection Slot' as <-. intros ->. exact (Away Place). }
         { intros i Al Away. refine (spill_other parent t e (get_reg S64 RDX t) i _ Al (slot_align _ _ _ _ Good)).
           intro Eq. subst i. now apply (Away d). }
         exact (fun n x k q => SelectInv.result_word md next parent rc t h e n x k q Good Cell). }
    eapply conclude; [exact (resume_pointer _ a root ge lo pc t rc d next Pending)|].
    intros dst last v (-> & -> & (s & off & [-> [Low Active]] & Before & Slot & Bytes) & Map).
    assert (Local : local_bytes parent t v).
    { intros p Away. rewrite Bytes. exact (private_slot _ _ _ _ (get_reg S64 RCX t) Slot Before p Away). }
    assert (Current : active_frame w md os a root parent next v).
    { eapply KeepFrame; [exact State|exact Active|reflexivity|exact Map|reflexivity|exact Local]. }
    split; [reflexivity|]. split; [reflexivity|]. split; [exact (Older _ Local)|]. split; [unfold PacketRoot.backed; rewrite Map; exact Back|]. split; [exact Current|].
    eapply adapter_pointer_roots with (mid:=t); [exact Live|exact Temp|exact Ready|exact Control'|exact Empty|exact Roots|exact Plan|exact Ctx|exact Current|exact Low|
      exact Before|exact Slot|reflexivity|reflexivity|exact Local|exact Bytes|exact Map|exact Origins|exact Program|exact Member|reflexivity|reflexivity|reflexivity].
  - destruct Home as (Temp & Wide & Home). destruct Pending as [Clear Write].
    assert (Roots : resident w md c next t).
    { refine (RootRecovery.recover_roots w md c root l site st m t entry parent pl rc ls K ro arrays [] 0 (RootSaved.root _ _ _ _ Ready) (fun n A B C => proj2 (Keep n A B C)) Homes Plan Ctx
        Framed Frame Chain Size Saved World Scan Lock _ (at_cut _ _ _ _ _ _ _ Empty)).
      intros n Class _. rewrite Res. intros [Eq|[]]. subst n.
      unfold pm,lo,layout_of in Temp. rewrite LocatedNeed.allocated_inventory in Temp.
      pose proof (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ V Member) Temp Class).
      destruct p; discriminate. }
    eapply conclude; [refine (resume_lane a root ge lo pc t rc d p next
      (fun v => resumed t parent next None next v) Clear _)|].
    2: { intros dst last v (-> & -> & Done). exact Done. }
    intro h. unfold rstore_key. destruct (nm_find d (rc_reg rc)) as [r|] eqn:Dest.
    + rewrite Wide. specialize (Write h). eexists. split.
      * eapply decoded_move with (i:=IMov S64 (SReg RAX) (home_register r));
          [auto|destruct r; reflexivity|intros; discriminate|reflexivity].
      * split; [reflexivity|]. split; [reflexivity|]. split; [intros;reflexivity|]. split; [exact Back|]. split.
        -- eapply KeepFrame; [exact State|exact Write|reflexivity|reflexivity|reflexivity|intros x Away; reflexivity].
        -- split; [|apply Registers; destruct r,p; reflexivity].
           eapply RootRecovery.register_roots; [apply ColdOrigin.source_preservation,ColdOrigin.source_entry;now right|exact Roots|intros; discriminate|reflexivity|reflexivity|destruct r,p; reflexivity].
    + destruct Write as (e & At & Good & Cell & Write). specialize (Write h).
      unfold slot_store,with_slot. rewrite At.
      assert (Ok : slot_ok rc parent (extracted p h t) e) by (destruct Good; constructor; assumption).
      assert (BP : get_reg S64 RBP (extracted p h t) = stack parent - 8) by (destruct p; exact (proj1 Frame)).
      eexists. split; [exact (save_slot a root lo next parent Bounds rc (extracted p h t) e "rax" RAX eq_refl Ok BP)|].
      split; [reflexivity|]. split; [reflexivity|]. split; [apply Older;exact (private_slot _ _ _ _ (get_reg S64 RAX (extracted p h t)) Good Frame)|]. split; [exact Back|].
      assert (Current : active_frame w md os a root parent next
        (set_bytes (write_at S64 (bytes t) (at_slot parent e) (get_reg S64 RAX (extracted p h t))) (extracted p h t))).
      { eapply KeepFrame; [exact State|exact Write|reflexivity|reflexivity|reflexivity|].
        exact (private_slot _ _ _ _ (get_reg S64 RAX (extracted p h t)) Good Frame). }
      split; [exact Current|]. eapply adapter_scalar_roots with (z:=get_reg S64 RAX (extracted p h t));
        [exact Live|exact Ready|exact Control'|exact Empty|exact Roots|exact Plan|exact Ctx|exact Current|exact Frame|exact Good|exact Cell|
         reflexivity|reflexivity|reflexivity|reflexivity|exact Origins|exact Program|exact Member|].
      destruct Home as (i & Slot & Place). rewrite At in Slot. injection Slot as <-. exists d,(lane_class p). auto.
Qed. End Resume.
