(** When another file returns a pointer, the caller still needs to
    save its [[lower]]. We show that the caller can take it from RCX
    just as it would after a call within the file. *)

From Stdlib Require Import List ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance Single ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Labels Amd64LoopGuard Amd64AuditCompiler
  Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation Gimso SelectRep SelectFile SelectStack
  SelectCall SelectDriver SelectInv SelectRetained SelectProjection SelectInvoke SelectMoves SelectResult SelectFragment
  OpenIR OpenLocated OpenReplay SelectImportLive SelectImportResult SelectImportRoots SelectImportLane.
From Backend Require SelectRuntime SelectFramed LocatedCuts LocatedNeed.
Import ListNotations.
Local Open Scope Z_scope.

Theorem resume_fast {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge c l call xs o m v entry parent pl rc
    ls K ro arrays dest k pc :
  let lo := layout_of md in let base := call_machine c in let lf := lc_frame l in let f := lf_fn lf in let pm := lo_place lo f in
  let fresh := mkLConfig (with_store lf (refresh (lf_store lf) v)) (lc_callers l) (lc_mem l) (lc_fuel l) in
  program_ok md ge -> SelectRuntime.ready w md c -> open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  returns_outside a c /\ SelectRuntime.sites_for w md c a -> (exists start, label_pc (output_lines os) (call_label c) = Some start) ->
  frame_ready l -> local_objects f = [] -> open_site ge (config_of lo l) call ->
  map_option (arg_x ge (view pm (lf_store lf))) (site_args call) = Some xs -> LinkedIR.accepted OutsideStep ge call xs (lc_mem l) o m ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> call_home pm rc dest -> site_result call = result_binding rc dest ->
  active_frame w md os a c parent fresh v -> backed c v -> chain md base (lc_callers l) parent v ls ->
  length (lc_callers l) = length ls ->
  SelectRuntime.typed (projection md (waiting_calls l call) (frame_link rc parent :: ls) base entry) w K m ro v ->
  SelectFramed.retained_world w md c m v K ro arrays -> SelectMap.mapped_slots w base K m v ->
  SelectRuntime.lock_state w (bytes v) (tls base) = SelectRuntime.released ->
  FileCall.registers K ro m (result_type rc dest) k v o ->
  (forall p, o = Ret (WPtr p) -> SelectRuntime.home_lower w K m ro v (get_reg S64 RCX v) (ptr_cap p)) ->
  resume_suffix md os pc -> (forall st, let next := resume_at l call m st in
    channel_window md os (lc_frame next) (lc_callers l) rc (result_slots dest) 0 pc /\ exists x, site os md x next pc) ->
  exists next, open_lstep OutsideStep ge lo l next /\ rep os md (inv_at w md os a ge
    (match dest with Plain _ => [] | Pair d => [d] end)) c next pc v.
Proof.
  intros lo base lf f pm fresh Program Ready Reach Replay Outside Origin Control Objects Site Args Safe Plan Ctx Framed Home Res
    State Back Chain Size Saved Heap Scan Lock Regs Root Suffix Window.
  pose proof Program as (V & PlainOK & Reads & Env).
  assert (Member : In (IFunc f) md).
  { destruct (open_reached_live _ _ _ _ _ _ V PlainOK Reads Env Ready Reach) as (state & Inv & _).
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
  destruct (bind_packet (LinkedIR.accepted OutsideStep) md ge l call xs m v Site Args o c parent pl rc (General dest) K ro k Safe V Member Plan Ctx
    Bounds Body Slots Home Res Packet Regs) as (st & Move & Pending).
  destruct (open_replay_import _ _ _ _ _ _ _ _ _ _ V PlainOK Reads Env Ready Replay Move Safe) as (Actual & Step & After).
  destruct (Window st) as [Win Point]. set (next := resume_at l call m st) in *.
  pose proof (import_cut _ _ _ _ _ _ call st m Program Ready Reach (proj2 (site_instruction _ _ _ Site))) as Empty.
  pose proof (proj2 (import_pointer _ _ _ _ _ _ _ _ V PlainOK Reads Env Ready Reach Site Step)) as Keep.
  assert (Control' : frame_ready next).
  { destruct Control as (_ & Locals & Fuel & _). split; [reflexivity|]. split; [exact Locals|]. split; [exact Fuel|intros; discriminate]. }
  assert (World : retained_on w md c next v K ro arrays).
  { destruct Heap as (cfg & Eq & Heap). destruct Heap. rewrite Eq in *. constructor; assumption. }
  assert (Restore : forall t, active md parent next t -> mapped t = mapped v -> local_bytes parent v t ->
    active_frame w md os a c parent next t).
  { intros t New Map Local. exact (keep_frame_local _ _ _ _ _ _ _ _ next t Ready State New eq_refl Map eq_refl Local). }
  exists next. split; [exact Actual|]. split; [exact Point|]. constructor; try assumption.
  - destruct Reach as (fuel & init & first & Neg & Start & Path). exists fuel,init,first. split; [exact Neg|].
    split; [exact Start|eapply rt_trans; [exact Path|now apply rt_step]].
  - destruct dest as [d|d].
    + refine (resuming w md os a c next pc v rc (General (Plain d)) Suffix _ ltac:(intros; discriminate)).
      split; [exact Control'|]. exists 0. split; [unfold stack_slack; lia|]. split; [exact Win|].
      destruct Pending as [P|(n & e & -> & Clear & Dest & At & Good & Cell & Write)].
      * left. intro h. destruct d as [d|].
        -- destruct P as (Clear & r & Reg & Write). split; [exact Clear|]. exists r. split; [exact Reg|].
           intro g. exists parent. apply Restore; [apply Write|reflexivity|intros p Away; reflexivity].
        -- destruct P as [Clear Write]. split; [exact Clear|]. intro g. exists parent.
           apply Restore; [apply Write|reflexivity|intros p Away; reflexivity].
      * right. split; [exact Empty|]. exists n,pl,parent,e. split; [reflexivity|]. split; [exact Plan|]. split; [exact Ctx|].
        split; [exact Dest|]. split; [exact At|]. split; [exact Cell|]. split; [exact Bounds|].
        intro h. split; [exact Clear|]. split; [exact Frame|]. split; [exact Good|]. intro g.
        apply Restore; [apply Write|reflexivity|exact (private_slot _ _ _ _ (get_reg S64 RDX v) Good Frame)].
    + refine (resuming_pointer w md os a c next pc v d rc 0 Objects Suffix Control' ltac:(unfold stack_slack; lia)
        Empty Win (ex_intro _ pl (conj Plan Ctx)) _).
      destruct Pending as [_ [(Clear & s & r & off & Bound & Reg & Wide & Slot & Good & Before & Write)|
        (e & off & Clear & Dest & At & Slot & Low & Good & Ok & Cell & Write)]].
      * left. intro h. split; [exact Clear|]. exists s,r,off. split; [exact Bound|]. split; [exact Reg|]. split; [exact Wide|].
        split; [exact Slot|]. split; [exact Good|]. split; [exact Before|]. intro g. destruct (Write g) as [-> [Low Active]].
        split; [apply Restore; [exact Active|reflexivity|exact (private_slot _ _ _ _ (get_reg S64 RCX v) Good Frame)]|exact Low].
      * right. exists parent,e,off. split; [exact Dest|]. split; [exact At|]. split; [exact Slot|]. split; [exact Low|].
        split; [exact Cell|]. split; [exact Bounds|]. intro h. split; [exact Clear|]. split; [exact Frame|].
        split; [exact Good|]. split; [exact Ok|]. intro g. apply Restore; [apply Write|reflexivity|now apply pair_local with rc].
  - destruct dest as [d|d].
    + refine (recover_roots w md c l call st m v entry parent pl rc ls K ro arrays [] (fun n A B C => proj2 (Keep n A B C))
        Objects Plan Ctx Framed Frame Chain Size Saved World Scan Lock _ (at_cut _ _ _ _ _ _ _ Empty)).
      intros n Class _. rewrite Res. destruct d as [d|]; [|easy]. intros [Eq|[]]. subst n.
      assert (Temp : In (d,if temp_is_w rc d then W else L) (pm_temps pm)) by
        (destruct Home as [(r & _ & _ & H)|(e & _ & _ & _ & H)]; exact H).
      unfold pm,lo,layout_of in Temp. rewrite LocatedNeed.allocated_inventory in Temp.
      pose proof (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ V Member) Temp Class).
      destruct (temp_is_w rc d); discriminate.
    + destruct Pending as [(cap & Ret & Read) _].
      refine (recover_roots w md c l call st m v entry parent pl rc ls K ro arrays [d] (fun n A B C => proj2 (Keep n A B C))
        Objects Plan Ctx Framed Frame Chain Size Saved World Scan Lock _ _).
      * intros n Class Other. rewrite Res. exact Other.
      * intro Active. split; [exact Active|]. eexists. split; [exact Read|exact (Root _ Ret)].
  - intro Has. exact (False_rect _ (Has Objects)).
Qed.
