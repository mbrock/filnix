(** A caller receives one result and one output memory. Before it
    projects that receipt to a linker step and a boundary step, it
    can extend the path to the first service with the same result. *)
From Stdlib Require Import List Relations ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics Identity ExternalMachine.
From Backend Require Import Amd64Machine Located LocatedAllocation Gimso SelectTerms SelectDriver
  SelectInv SelectLiveness SelectStack SelectImportResult OpenIR OpenLocated OpenReplay.
From Backend Require SelectRuntime SelectTrack ServiceFirst.
Local Open Scope Z_scope.

Section Caller.
Variable extra : list Values.ptr.
Variable L : LinkedIR.links.
Variable md : Syntax.module.
Variable ge : genv.
Local Abbreviation E := (LinkedIR.E_link_roots extra L).
Local Abbreviation lo := (layout_of md).

(** A core instruction supplies the same region facts as ordinary
    replay. An import gets both facts from the accepted return. *)
Definition edge_by (effect : OpenIR.effect) l next := open_lstep (LinkedIR.accepted effect) ge lo l next /\
  (regions_ok (lc_mem l) -> persists (lc_mem l) (lc_mem next) /\ regions_ok (lc_mem next)).

Lemma receipt_by (effect : OpenIR.effect) l next site xs o : open_lstep (LinkedIR.accepted effect) ge lo l next ->
  LinkedIR.accepted effect ge site xs (lc_mem l) o (lc_mem next) -> edge_by effect l next.
Proof.
  intros Move [_ Safe]. split; [exact Move|]. intro Ok.
  destruct (Safe Ok) as [_ _ Bounds Keep _]. now split.
Qed.
Definition edge := edge_by E.
Definition receipt := receipt_by E.

Definition prefix c l := open_reached (ServiceFirst.paid extra L) md ge c l /\ open_replay E md ge c l.

(** The located path keeps both halves of each receipt. Replay uses
    the linker half of that very move, including any register losses. *)
Lemma advance_prefix c l next : program_ok md ge -> In (IFunc (call_function c)) md ->
  prefix c l -> edge l next -> prefix c next /\ open_lstep E ge lo l next.
Proof.
  intros (V & Plain & Reads & Env) Member [Path Old] [Move Law].
  assert (Ok : regions_ok (lc_mem l)) by exact (conj (proj1 Old) (proj1 (proj2 Old))).
  destruct (Law Ok) as (Keep & Fit & Empty).
  assert (Project : forall F : effect,
    (forall s xs o t, LinkedIR.accepted E ge s xs (lc_mem l) o t -> F ge s xs (lc_mem l) o t) ->
    open_lstep F ge lo l next).
  { intros F Sub. destruct Move; [now apply located_core|].
    eapply located_import; [eassumption|eassumption|eassumption|apply Sub; eassumption|eassumption..]. }
  pose proof (Project E (fun _ _ _ _ H => proj1 H)) as Actual.
  split; [split|exact Actual].
  - eapply SelectTrack.extend_run; [exact Path|]. apply rt_step. apply Project.
    intros s xs o t [Run Bound]. exact (conj Run (Bound Ok)).
  - exact (open_replay_member _ _ _ _ _ _ V Plain Reads Env Member Old Actual Keep Fit Empty).
Qed.

Theorem from_entry w c l : program_ok md ge -> SelectRuntime.ready w md c ->
  reached_by (clos_refl_trans lconfig edge) md c l -> prefix c l.
Proof.
  intros Program Ready (n & init & first & Neg & Start & Run).
  assert (Base : prefix c first).
  { destruct Program as (V & Plain & Reads & Env). split.
    - exists n,init,first. split; [exact Neg|]. split; [exact Start|apply rt_refl].
    - exact (open_replay_start _ _ _ _ _ _ _ _ V Plain Reads Ready Start). }
  clear Start. revert Base. induction Run as [x y Step|x|x y z _ A _ B]; auto.
  intro Before. exact (proj1 (advance_prefix _ _ _ Program (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))) Before Step)).
Qed.

(** A local prefix has no receipt. The region table stays unchanged
    across each of its steps, even when the bytes change. *)
Corollary local w c l names : program_ok md ge -> SelectRuntime.ready w md c ->
  reached_by (local_path ge lo names) md c l -> prefix c l.
Proof.
  intros Program Ready (n & init & first & Neg & Start & Run). apply (from_entry w c l Program Ready).
  exists n,init,first. split; [exact Neg|]. split; [exact Start|]. clear Start.
  induction Run as [x y (Step & _ & Same & _)|x|x y z _ A _ B].
  - apply rt_step. split; [now apply located_core|]. intro Ok. split; [now apply persists_same|].
    unfold regions_ok. now rewrite Same.
  - apply rt_refl.
  - eapply rt_trans; eassumption.
Qed.
End Caller.

From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Flow Amd64Procedure
  Amd64File Amd64AuditCompiler Amd64StaticUsesLines SelectRep SelectFile SelectFragment SelectCall
  SelectRetained SelectProjection SelectInvoke SelectImportRoots SelectImportLane SelectImportResume.
From Backend Require SelectFramed SelectLocalState.
Import ListNotations.

(** The ordinary copy theorem works for any effect. Choosing accepted
    calls as that effect retains its move without changing the code
    that restores the caller's registers. The original receipt already
    proves the boundary condition for this choice. *)
Theorem resume extra L {result : FileCall.exit_contract} w md os {rt} (a : addresses rt (output_lines os)) ge c
    l site xs o m t entry parent pl rc ls K ro arrays dest k pc :
  let E := LinkedIR.E_link_roots extra L in let lo := layout_of md in let base := call_machine c in
  let lf := lc_frame l in let f := lf_fn lf in let pm := lo_place lo f in
  let fresh := mkLConfig (with_store lf (refresh (lf_store lf) t)) (lc_callers l) (lc_mem l) (lc_fuel l) in
  prefix extra L md ge c l -> program_ok md ge -> SelectRuntime.ready w md c ->
  open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  frame_ready l -> (forall st, let next := resume_at l site m st in
    SelectLocalState.live w md c next t /\ local_roots w md c next t K ro) -> open_site ge (config_of lo l) site ->
  map_option (arg_x ge (view pm (lf_store lf))) (site_args site) = Some xs -> LinkedIR.accepted E ge site xs (lc_mem l) o m ->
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
    prefix extra L md ge c next /\ open_lstep E ge lo l next /\
    open_reached LinkedIR.E_boundary md ge c next /\ open_replay LinkedIR.E_boundary md ge c next /\
    frame_ready next /\ fragment result a c ge lo (resumed w md os a c parent next)
      (rfast_result rc Registers (channels_of dest)) pc next t.
Proof.
  intros E lo base lf f pm fresh Before Program Ready Reach Replay Control Locals Site Args Safe Plan Ctx Framed Home Res
    State Back Chain Size Saved Heap Origins Scan Lock Regs Root.
  destruct (resume_import (result:=result) (OutsideStep:=LinkedIR.accepted E) w md os a ge c l site xs o m t entry
    parent pl rc ls K ro arrays dest k pc Program Ready Reach Replay Control Locals Site Args (conj Safe (proj2 Safe))
    Plan Ctx Framed Home Res State Back Chain Size Saved Heap Origins Scan Lock Regs Root) as (st & Move & Rest).
  destruct (advance_prefix extra L md ge c l _ Program (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))) Before
      (receipt extra L md ge l _ site xs o Move Safe)) as [After Actual].
  exists st. exact (conj After (conj Actual Rest)).
Qed.
