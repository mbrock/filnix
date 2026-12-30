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

Lemma conclude {rt code} (a : addresses rt code) c ge lo result lines pc l u
    (post done : option target -> lconfig -> machine -> Prop) :
  fragment result a c ge lo post lines pc l u -> (forall dst next v, post dst next v -> done dst next v) ->
  fragment result a c ge lo done lines pc l u.
Proof.
  revert pc l u. induction lines as [|line tail IH]; intros pc l u Run End; [now apply End|].
  destruct line as [[|name]| |op suf args|]; try contradiction; [now apply IH|].
  destruct Run as [Safe Run]. split; [exact Safe|]. intro h. specialize (Run h).
  destruct (file_step a h pc (Ins op suf args) u) as [[[j|why] v]|]; [|exact Run|contradiction].
  destruct Run as (l' & Reach & [[-> Rest]|(dst & At & Post)]); exists l'; split; try assumption.
  - left. split; [reflexivity|now apply IH].
  - right. exists dst. split; [exact At|now apply End].
Qed.

Section Resume.
Context {result : FileCall.exit_contract}.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (c : function_call).
Let lo := layout_of md.
Let base := call_machine c.
Definition resumed parent next (dst : option target) last v := dst = None /\ last = next /\ backed c v /\
  active_frame w md os a c parent next v /\ resident w md c next v /\ SelectLocalState.live w md c next v.

Theorem resume_import l site xs o m t entry parent pl rc ls K ro arrays dest k pc :
  let lf := lc_frame l in let f := lf_fn lf in let pm := lo_place lo f in
  let fresh := mkLConfig (with_store lf (refresh (lf_store lf) t)) (lc_callers l) (lc_mem l) (lc_fuel l) in
  program_ok md ge -> SelectRuntime.ready w md c -> open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  frame_ready l -> (forall st, let next := resume_at l site m st in
    SelectLocalState.live w md c next t /\ local_roots w md c next t K ro) -> open_site ge (config_of lo l) site ->
  map_option (arg_x ge (view pm (lf_store lf))) (site_args site) = Some xs -> LinkedIR.accepted OutsideStep ge site xs (lc_mem l) o m ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> home_of pm rc dest -> site_result site = binding_of rc dest ->
  active_frame w md os a c parent fresh t -> backed c t -> chain md base (lc_callers l) parent t ls ->
  waiting_all w md K m ro t (lc_callers l) ls ->
  SelectRuntime.typed (projection md (waiting_calls l site) (frame_link rc parent :: ls) base entry) w K m ro t ->
  SelectFramed.retained_world w md c m t K ro arrays -> SelectRuntime.origin_links w rt ->
  SelectMap.mapped_slots w base K m t -> SelectRuntime.lock_state w (bytes t) (tls base) = SelectRuntime.released ->
  caller_registers m t K ro (type_of rc dest) k o ->
  (forall p, o = Ret (WPtr p) -> SelectRuntime.home_lower w K m ro t (get_reg S64 RCX t) (ptr_cap p)) ->
  exists st, let next := resume_at l site m st in
    open_lstep OutsideStep ge lo l next /\ open_reached LinkedIR.E_boundary md ge c next /\ open_replay LinkedIR.E_boundary md ge c next /\
    frame_ready next /\ fragment result a c ge lo (resumed parent next)
      (rfast_result rc Registers (channels_of dest)) pc next t.
Proof.
  intros lf f pm fresh Program Ready Reach Replay Control Locals Site Args Safe Plan Ctx Framed Home Res State Back Chain Size Saved Heap Origins Scan Lock Regs Root.
  pose proof Program as (V & PlainOK & Reads & Env).
  assert (Member : In (IFunc f) md).
  { destruct (open_reached_live _ _ _ _ _ _ V PlainOK Reads Env Ready Reach) as (state & Inv & _).
    unfold f,lf. inversion Inv; assumption. }
  destruct (here _ _ _ _ _ _ _ _ State) as (q & r & A & B & Body).
  change (Abi.lower_function (Abi.module_symbols md) f = Some q) in A. rewrite Plan in A. injection A as <-.
  change (allocated_context (Abi.module_symbols md) f pl = Some r) in B. rewrite Ctx in B. injection B as <-.
  assert (Slots : forall d k off, In (d,k) (pm_temps pm) -> occupies pm d k (HSlot off) -> slot_ok rc parent t off).
  { intros d kind off Class At. assert (Eq : pm = allocated_placement f pl rc).
    { change (function_placement (Abi.module_symbols md) f = allocated_placement f pl rc). unfold function_placement. now rewrite Plan,Ctx. }
    rewrite Eq in Class,At. exact (SelectInv.slots _ _ _ _ _ _ _ _ State pl rc d kind off Plan Ctx Class At). }
  pose proof (LinkedIR.packet_ok _ _ _ _ (proj2 Safe (conj (proj1 Replay) (proj1 (proj2 Replay))))) as Packet.
  destruct (bind_packet (LinkedIR.accepted OutsideStep) md ge l site xs m t Site Args o c parent pl rc dest K ro k Safe V Member Plan Ctx
    (bounds_at _ _ _ _ _ _ _ _ State) Body Slots Home Res Packet Regs) as (st & Move & Pending).
  destruct (open_replay_import _ _ _ _ _ _ _ _ _ _ V PlainOK Reads Env Ready Replay Move Safe) as (Actual & Step & After).
  set (next := resume_at l site m st) in *.
  pose proof (import_cut _ _ _ _ _ _ site st m Program Ready Reach (proj2 (site_instruction _ _ _ Site))) as Empty. fold next in Empty.
  pose proof (proj2 (import_pointer _ _ _ _ _ _ _ _ V PlainOK Reads Env Ready Reach Site Step)) as Keep.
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
  destruct dest as [[d|d]|p d|x y]; cbn [home_of binding_of] in Home,Res; try contradiction.
  - assert (Roots : resident w md c next t).
    { refine (recover_roots w md c l site st m t entry parent pl rc ls K ro arrays [] 0 (fun n A B C => proj2 (Keep n A B C)) Homes Plan Ctx
        Framed Frame Chain Size Saved World Scan Lock _ (at_cut _ _ _ _ _ _ _ Empty)).
      intros n Class _. rewrite Res. destruct d as [d|]; [|easy]. intros [Eq|[]]. subst n.
      assert (Temp : In (d,if temp_is_w rc d then W else L) (pm_temps pm)) by
        (destruct Home as [(r & _ & _ & A)|(e & _ & _ & _ & A)]; exact A).
      unfold pm,lo,layout_of in Temp. rewrite LocatedNeed.allocated_inventory in Temp.
      pose proof (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ V Member) Temp Class).
      destruct (temp_is_w rc d); discriminate. }
    destruct Pending as [Pending|(n & e & -> & Clear & Dest & At & Good & Cell & Write)].
    2: { eapply conclude; [refine (resume_spilled a c ge lo pc t rc n next parent e
           (fun v => exists h, v = install_slot parent e h t) Clear Bounds Frame Dest At Good _); intro h; now exists h|].
         intros dst last v (-> & -> & h & ->).
         assert (Current : active_frame w md os a c parent next (install_slot parent e h t)).
         { eapply keep_frame_local; [exact Ready|exact State|exact (Write h)|reflexivity|reflexivity|reflexivity|].
           exact (private_slot _ _ _ _ (get_reg S64 RDX t) Good Frame). }
         split; [reflexivity|]. split; [reflexivity|]. split; [exact Back|]. split; [exact Current|].
         eapply scalar_roots with (z:=get_reg S64 RDX t); [exact Live|exact Ready|exact Control'|exact Empty|exact Roots|exact Plan|exact Ctx|exact Current|
           exact Frame|exact Good|exact Cell|reflexivity|reflexivity|reflexivity|reflexivity|exact Origins|exact Program|exact Member|].
         destruct Home as [(r & Get & _)|(i & _ & Slot & Place & Temp)]; [congruence|].
         rewrite At in Slot. injection Slot as <-. exists n,(if temp_is_w rc n then W else L). auto. }
    eapply conclude; [exact (resume_register _ a c ge lo pc t rc d next Pending)|].
    intros dst last v (-> & -> & Active & Bytes & Map & BP). split; [reflexivity|]. split; [reflexivity|].
    split; [unfold backed; rewrite Map; exact Back|]. split.
    + eapply keep_frame_local; [exact Ready|exact State|exact Active|reflexivity|exact Map|reflexivity|intros p Away; now rewrite Bytes].
    + split; [|exact (Registers _ Bytes BP)]. eapply register_roots; [exact Ready|exact Roots|intros; discriminate|exact Bytes|exact Map|exact BP].
  - destruct Pending as [(cap & Ret & Read) Pending].
    assert (Temp : In (d,P) (pm_temps pm)) by
      (destruct Home as [(r & i & _ & _ & _ & _ & _ & T)|(e & i & _ & _ & _ & _ & _ & _ & _ & T)]; exact T).
    assert (Roots : resident_with [d] w md c next t).
    { refine (recover_roots w md c l site st m t entry parent pl rc ls K ro arrays [d] 0 (fun n A B C => proj2 (Keep n A B C)) Homes Plan Ctx
        Framed Frame Chain Size Saved World Scan Lock _ _).
      - intros n Class Old. rewrite Res. exact Old.
      - intro Active. split; [exact Active|]. eexists. split; [exact Read|exact (Root _ Ret)]. }
    destruct Pending as [Pending|(e & off & Clear & Dest & At & Slot & Low & Good & Ok & Cell & Write)].
    2: { eapply conclude; [refine (resume_spilled_pointer a c ge lo pc t rc d next parent e off
           (fun v => exists h, v = install_pair parent e off h t) Clear Bounds Frame Dest At Good Slot Ok _); intro h; now exists h|].
         intros dst last v (-> & -> & h & ->).
         pose proof (pair_local _ _ _ _ _ h Frame Good Ok) as Local.
         assert (Current : active_frame w md os a c parent next (install_pair parent e off h t)).
         { eapply keep_frame_local; [exact Ready|exact State|exact (Write h)|reflexivity|reflexivity|reflexivity|exact Local]. }
         split; [reflexivity|]. split; [reflexivity|]. split; [exact Back|]. split; [exact Current|].
         eapply pointer_roots with (mid:=install_slot parent e h t); [exact Live|exact Temp|exact Ready|exact Control'|exact Empty|exact Roots|
           exact Plan|exact Ctx|exact Current|exact Low|exact Frame|exact Ok|reflexivity|reflexivity|exact Local|reflexivity|reflexivity|
           exact Origins|exact Program|exact Member| | |].
         { intros i Al Away. refine (spill_other parent t e (get_reg S64 RDX t) i _ Al (slot_align _ _ _ _ Good)).
           destruct Home as [(r & j & Get & _)|(i' & j & _ & Slot' & Place & _)]; [congruence|].
           rewrite At in Slot'. injection Slot' as <-. intros ->. exact (Away Place). }
         { intros i Al Away. refine (spill_other parent t e (get_reg S64 RDX t) i _ Al (slot_align _ _ _ _ Good)).
           intro Eq. subst i. now apply (Away d). }
         exact (fun n x k q => SelectInv.result_word md next parent rc t h e n x k q Good Cell). }
    eapply conclude; [exact (resume_pointer _ a c ge lo pc t rc d next Pending)|].
    intros dst last v (-> & -> & (s & off & [-> [Low Active]] & Before & Slot & Bytes) & Map).
    assert (Local : local_bytes parent t v).
    { intros p Away. rewrite Bytes. exact (private_slot _ _ _ _ (get_reg S64 RCX t) Slot Before p Away). }
    assert (Current : active_frame w md os a c parent next v).
    { eapply keep_frame_local; [exact Ready|exact State|exact Active|reflexivity|exact Map|reflexivity|exact Local]. }
    split; [reflexivity|]. split; [reflexivity|]. split; [unfold backed; rewrite Map; exact Back|]. split; [exact Current|].
    eapply pointer_roots with (mid:=t); [exact Live|exact Temp|exact Ready|exact Control'|exact Empty|exact Roots|exact Plan|exact Ctx|exact Current|exact Low|
      exact Before|exact Slot|reflexivity|reflexivity|exact Local|exact Bytes|exact Map|exact Origins|exact Program|exact Member|reflexivity|reflexivity|reflexivity].
  - destruct Home as (Temp & Wide & Home). destruct Pending as [Clear Write].
    assert (Roots : resident w md c next t).
    { refine (recover_roots w md c l site st m t entry parent pl rc ls K ro arrays [] 0 (fun n A B C => proj2 (Keep n A B C)) Homes Plan Ctx
        Framed Frame Chain Size Saved World Scan Lock _ (at_cut _ _ _ _ _ _ _ Empty)).
      intros n Class _. rewrite Res. intros [Eq|[]]. subst n.
      unfold pm,lo,layout_of in Temp. rewrite LocatedNeed.allocated_inventory in Temp.
      pose proof (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ V Member) Temp Class).
      destruct p; discriminate. }
    eapply conclude; [refine (resume_lane a c ge lo pc t rc d p next
      (fun v => backed c v /\ active_frame w md os a c parent next v /\ resident w md c next v /\ SelectLocalState.live w md c next v) Clear _)|].
    2: { intros dst last v (-> & -> & Done). split; [reflexivity|now split]. }
    intro h. unfold rstore_key. destruct (nm_find d (rc_reg rc)) as [r|] eqn:Dest.
    + rewrite Wide. specialize (Write h). eexists. split.
      * eapply decoded_move with (i:=IMov S64 (SReg RAX) (home_register r));
          [auto|destruct r; reflexivity|intros; discriminate|reflexivity].
      * split; [exact Back|]. split.
        -- eapply keep_frame_local; [exact Ready|exact State|exact Write|reflexivity|reflexivity|reflexivity|intros x Away; reflexivity].
        -- split; [|apply Registers; destruct r,p; reflexivity].
           eapply register_roots; [exact Ready|exact Roots|intros; discriminate|reflexivity|reflexivity|destruct r,p; reflexivity].
    + destruct Write as (e & At & Good & Cell & Write). specialize (Write h).
      unfold slot_store,with_slot. rewrite At.
      assert (Ok : slot_ok rc parent (extracted p h t) e) by (destruct Good; constructor; assumption).
      assert (BP : get_reg S64 RBP (extracted p h t) = stack parent - 8) by (destruct p; exact (proj1 Frame)).
      eexists. split; [exact (save_slot a c lo next parent Bounds rc (extracted p h t) e "rax" RAX eq_refl Ok BP)|].
      split; [exact Back|].
      assert (Current : active_frame w md os a c parent next
        (set_bytes (write_at S64 (bytes t) (at_slot parent e) (get_reg S64 RAX (extracted p h t))) (extracted p h t))).
      { eapply keep_frame_local; [exact Ready|exact State|exact Write|reflexivity|reflexivity|reflexivity|].
        exact (private_slot _ _ _ _ (get_reg S64 RAX (extracted p h t)) Good Frame). }
      split; [exact Current|]. eapply scalar_roots with (z:=get_reg S64 RAX (extracted p h t));
        [exact Live|exact Ready|exact Control'|exact Empty|exact Roots|exact Plan|exact Ctx|exact Current|exact Frame|exact Good|exact Cell|
         reflexivity|reflexivity|reflexivity|reflexivity|exact Origins|exact Program|exact Member|].
      destruct Home as (i & Slot & Place). rewrite At in Slot. injection Slot as <-. exists d,(lane_class p). auto.
Qed.
End Resume.
