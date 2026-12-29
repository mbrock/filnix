(** A normal return lets the caller advance past the call. We use
    the same outcome and memory for the IR step and the machine moves.
    The last move restores every live [[root]], including aliases of
    the pointer result. *)

From Stdlib Require Import List ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance Single ExternalMachine.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64File Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation
  Gimso SelectRep SelectFile SelectFragment SelectStack SelectCall SelectDriver SelectInv SelectMoves SelectResult
  SelectRetained SelectProjection SelectInvoke OpenIR OpenLocated OpenReplay SelectImportLive SelectImportResult SelectImportRoots.
From Backend Require SelectRuntime SelectFramed SelectContext LocatedCuts LocatedNeed.
Import ListNotations.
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
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (c : function_call).
Let lo := layout_of md.
Let base := call_machine c.
Definition resumed parent next (dst : option target) last v := dst = None /\ last = next /\ backed c v /\
  active_frame w md os a c parent next v /\ resident w md c next v.

Theorem resume_import l site xs o m t entry parent pl rc ls K ro arrays dest k pc :
  let lf := lc_frame l in let f := lf_fn lf in let pm := lo_place lo f in
  let fresh := mkLConfig (with_store lf (refresh (lf_store lf) t)) (lc_callers l) (lc_mem l) (lc_fuel l) in
  program_ok md ge -> SelectRuntime.ready w md c -> open_reached E_safe md ge c l -> open_replay E_safe md ge c l ->
  frame_ready l -> external_site ge (config_of lo l) site ->
  map_option (arg_x ge (view pm (lf_store lf))) (site_args site) = Some xs -> E_safe ge site xs (lc_mem l) o m ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> result_home pm rc dest -> site_result site = result_binding rc dest ->
  active_frame w md os a c parent fresh t -> backed c t -> chain md base (lc_callers l) parent t ls ->
  length (lc_callers l) = length ls ->
  SelectRuntime.typed (projection md (waiting_calls l site) (frame_link rc parent :: ls) base entry) w K m ro t ->
  SelectFramed.retained_world w md c m t K ro arrays -> SelectRuntime.lock_state w (bytes t) (tls base) = SelectRuntime.released ->
  FileCall.registers K ro m (result_type rc dest) k t o ->
  (forall p, o = Ret (WPtr p) -> SelectRuntime.home_lower w K m ro t (get_reg S64 RCX t) (ptr_cap p)) ->
  exists st, let next := resume_at l site m st in
    open_lstep E_safe ge lo l next /\ open_reached E_safe md ge c next /\ open_replay E_safe md ge c next /\
    frame_ready next /\ fragment (FileCall.result (SelectRuntime.function_lower w)) a c ge lo (resumed parent next)
      (rfast_result rc Registers (result_slots dest)) pc next t.
Proof.
  intros lf f pm fresh Program Ready Reach Replay Control Site Args Safe Plan Ctx Framed Home Res State Back Chain Size Saved Heap Lock Regs Root.
  pose proof Program as (V & PlainOK & Reads & Env).
  assert (Member : In (IFunc f) md).
  { destruct (open_reached_live _ _ _ _ _ _ V PlainOK Reads Env Ready Reach) as (state & Inv & _).
    unfold f,lf. inversion Inv; assumption. }
  destruct (here _ _ _ _ _ _ _ _ State) as (q & r & A & B & Body).
  change (Abi.lower_function (Abi.module_symbols md) f = Some q) in A. rewrite Plan in A. injection A as <-.
  change (allocated_context (Abi.module_symbols md) f pl = Some r) in B. rewrite Ctx in B. injection B as <-.
  assert (Slots : forall d off, In (d,P) (pm_temps pm) -> pm_lower pm d = HSlot off -> slot_ok rc parent t off).
  { intros d off Class Low. assert (Eq : pm = allocated_placement f pl rc).
    { change (function_placement (Abi.module_symbols md) f = allocated_placement f pl rc). unfold function_placement. now rewrite Plan,Ctx. }
    rewrite Eq in Class,Low. exact (SelectInv.slots _ _ _ _ _ _ _ _ State pl rc d P off Plan Ctx Class (or_intror (conj eq_refl (eq_sym Low)))). }
  assert (Packet : exists ys, result_packet (site_result site) o ys).
  { destruct Safe as (? & ? & ? & ? & ? & ys & _ & _ & _ & _ & _ & Result & _). now exists ys. }
  destruct (bind_packet E_safe md ge l site xs m t Site Args o c parent pl rc dest K ro k Safe V Member Plan Ctx
    (bounds_at _ _ _ _ _ _ _ _ State) Body Slots Home Res Packet Regs) as (st & Step & Pending).
  set (next := resume_at l site m st) in *.
  pose proof (import_cut _ _ _ _ _ _ _ st m Program Ready Reach Site) as Empty. fold next in Empty.
  assert (Control' : frame_ready next).
  { destruct Control as (_ & Locals & Fuel & _). split; [reflexivity|]. split; [exact Locals|]. split; [exact Fuel|intros; discriminate]. }
  exists st. split; [exact Step|]. split.
  { destruct Reach as (fuel & init & first & Neg & Start & Path). exists fuel,init,first. split; [exact Neg|].
    split; [exact Start|eapply rt_trans; [exact Path|now apply rt_step]]. }
  split; [exact (open_replay_import _ _ _ _ _ _ _ _ _ _ V PlainOK Reads Env Ready Replay Step Safe)|].
  split; [exact Control'|].
  assert (World : retained_on w md c next t K ro arrays).
  { destruct Heap as (last & Eq & Heap). destruct Heap. rewrite Eq in *. constructor; assumption. }
  pose proof (body_frame _ _ _ _ _ Body) as Frame.
  destruct dest as [d|d].
  - assert (Roots : resident w md c next t).
    { refine (recover_roots _ _ _ _ _ _ _ st m t entry parent pl rc ls K ro arrays [] Program Ready Reach Site Step Plan Ctx
        Framed Frame Chain Size Saved World Lock _ (at_cut _ _ _ _ _ _ _ Empty)).
      intros n Class _. rewrite Res. destruct d as [d|]; [|easy]. intros [Eq|[]]. subst n.
      destruct Home as (r & _ & _ & Temp). unfold pm,lo,layout_of in Temp. rewrite LocatedNeed.allocated_inventory in Temp.
      pose proof (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ V Member) Temp Class).
      destruct (temp_is_w rc d); discriminate. }
    eapply conclude; [exact (resume_register _ a c ge lo pc t rc d next Pending)|].
    intros dst last v (-> & -> & Active & Bytes & Map & BP). split; [reflexivity|]. split; [reflexivity|].
    split; [unfold backed; rewrite Map; exact Back|]. split.
    + eapply keep_frame_local; [exact Ready|exact State|exact Active|reflexivity|exact Map|reflexivity|intros p Away; now rewrite Bytes].
    + eapply register_roots; [exact Ready|exact Roots|intros; discriminate|exact Bytes|exact Map|exact BP].
  - destruct Pending as [(cap & Ret & Read) Pending].
    assert (Roots : resident_with [d] w md c next t).
    { refine (recover_roots _ _ _ _ _ _ _ st m t entry parent pl rc ls K ro arrays [d] Program Ready Reach Site Step Plan Ctx
        Framed Frame Chain Size Saved World Lock _ _).
      - intros n Class Old. rewrite Res. exact Old.
      - intro Active. split; [exact Active|]. eexists. split; [exact Read|exact (Root _ Ret)]. }
    eapply conclude; [exact (resume_pointer _ a c ge lo pc t rc d next Pending)|].
    intros dst last v (-> & -> & (s & off & [-> [Low Active]] & Before & Slot & Bytes) & Map).
    assert (Local : local_bytes parent t v).
    { intros p Away. rewrite Bytes. exact (private_slot _ _ _ _ (get_reg S64 RCX t) Slot Before p Away). }
    assert (Current : active_frame w md os a c parent next v).
    { eapply keep_frame_local; [exact Ready|exact State|exact Active|reflexivity|exact Map|reflexivity|exact Local]. }
    split; [reflexivity|]. split; [reflexivity|]. split; [unfold backed; rewrite Map; exact Back|]. split; [exact Current|].
    eapply pointer_roots with (mid:=t); [exact Ready|exact Control'|exact Empty|exact Roots|exact Plan|exact Ctx|exact Current|exact Low|
      exact Before|exact Slot|reflexivity|reflexivity|exact Local|exact Bytes|exact Map|reflexivity].
Qed.
End Resume.
