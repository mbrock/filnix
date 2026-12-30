(** A call can free an object even when the caller still holds a pointer
    to it. The [[validator]] discards earlier checks at the call. We keep
    the original IR values so we can justify new checks even after the
    allocator has reused a dead temporary's register. *)

From Stdlib Require Import List Relations ZArith.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics Machine Validate Sites
  Walk Steps Identity Invariant Single Persistence Doomed ExternalCalls ExternalMachine.
From Backend Require Import Located LocatedAllocation LocatedLive LocatedNeed Gimso SelectDriver
  SelectLiveness LocatedSharedCaps OpenIR OpenLocated.
From Backend Require SelectRuntime.
Import ListNotations.
Local Open Scope Z_scope.

Module Returns := ExternalMachine InterpRuntime.

(** A return binds only the destination names. The definition sites of
    earlier values therefore still explain them at the next instruction. *)
Lemma return_scope ge md c site o e m' : checked_module md -> open_site ge c site ->
  returned_env (site_result site) o (fr_env (c_frame c)) = Some e ->
  persists (c_mem c) m' -> sinv ge md c -> sinv ge md (resume_external c site e m').
Proof.
  intros V Site Bind Keep [[Shape Valid] Callers].
  destruct (site_instruction _ _ _ Site) as (Good & i & At & Kind).
  destruct Valid as [Bad|Scope]; [contradiction|].
  unfold shaped in Shape. cbv zeta in Shape. rewrite At in Shape.
  destruct Shape as (M & Reach & b & k & B & Bound & Suffix & Jump).
  destruct (skipn_cons _ _ _ _ _ (eq_sym Suffix)) as (Nth & Rest & Len).
  split; [|exact (callers_mem _ _ _ _ _ Callers Keep)]. split.
  - split; [exact M|]. split; [exact Reach|]. exists b,(S k). auto.
  - right. refine (scope_step _ _ (c_frame c) (c_frame (resume_external c site e m')) _ _ _ _ _
      i
      V M eq_refl Reach B Nth _ _ _ Keep _ Scope).
    + rewrite At,Suffix. exact (point_site_exec _ _ _ _ _ B Bound).
    + cbn [resume_external c_frame fr_fn fr_at]. rewrite <- Rest. exact (point_site_exec _ _ _ _ _ B Len).
    + destruct Kind as [->|[q ->]]; rewrite ?call_defs, ?raw_call_defs;
        exact (fun a N => returned_env_other _ _ _ _ _ Bind N).
    + destruct Kind as [->|[q ->]]; discriminate.
Qed.

(** The caller cannot enter an import with a pending [[trap]]. An
    allocation cannot start one either. Only a failed early check can
    leave the active frame [[doomed]]. *)
Lemma allocation_pending ge md c q k base : Semantics.step ge c = Fresh q k ->
  dinv ge md c -> dinv ge md (k base).
Proof.
  intros S Old Bad. exfalso. destruct (fr_doomed (c_frame c)) as [why|] eqn:D.
  - assert (H : fr_doomed (c_frame c) <> None) by congruence.
    exact (InterpDoom.doomed_not_fresh _ _ _ _ _ H (Old H) S).
  - destruct (fr_at (c_frame c)) as [xs l|l from|l [|i rest] j] eqn:At.
    + destruct (step_snapshot_fresh _ _ _ _ _ _ At S base) as (_ & _ & _ & Doom & _).
      rewrite Doom,D in Bad. contradiction.
    + exact (step_enter_fresh _ _ _ _ _ _ At S).
    + unfold Semantics.step in S. rewrite At in S. exact (jump_step_not_fresh _ _ _ _ _ _ S).
    + destruct (step_exec_cons _ _ _ _ _ _ _ At S ltac:(discriminate) ltac:(discriminate))
        as (_ & out & od & X & Doom & Next).
      destruct (inst_next_fresh _ _ _ _ _ _ _ _ Next) as (h & Result & Eq).
      rewrite Eq in Bad. destruct (h base) as [[e ls] m].
      destruct (doomed_result_fresh _ _ _ _ _ _ D Doom) as [->|(? & ? & ->)];
        [apply Bad; reflexivity|discriminate Result].
Qed.

Definition justified ge md c := sinv ge md c /\ InterpPersistence.I.inv ge md (c,0) /\ dinv ge md c.

Lemma justified_entry ge md f xs fr m fuel : checked_module md -> In (IFunc f) md ->
  call_frame f xs = Some fr -> justified ge md (mkConfig fr [] m fuel).
Proof.
  intros V M Frame. split; [exact (InterpSingle.start_sinv _ _ _ _ _ _ _ V M Frame)|].
  split; [exact (InterpPersistence.start_inv _ _ _ _ _ _ _ 0 V M Frame)|].
  intro Bad. exfalso. apply Bad. exact (proj1 (proj2 (call_frame_entry f (xs,xs) fr Frame))).
Qed.

(** Both kinds of call discard the checks that came before them.
    The validator therefore accepts the remaining instructions with
    no live checks, even when the callee has changed memory. *)
Lemma return_facts ge md c site e m' : open_site ge c site ->
  InterpPersistence.I.inv ge md (c,0) -> InterpPersistence.I.inv ge md (resume_external c site e m',0).
Proof.
  intros Site [(M & Locals & Point) Stack]. split; [|exact Stack].
  destruct (site_instruction _ _ _ Site) as (Good & i & At & Kind).
  destruct Point as [Bad|Point]; [contradiction|].
  apply (InterpPersistence.I.parked_resume ge md m'
    (mkFrame (fr_fn (c_frame c)) (fr_env (c_frame c)) (fr_locals (c_frame c)) None
      (Exec (site_label site) (site_rest site) (site_jump site))) e).
  destruct (InterpPersistence.I.point_ok_exec_inv _ _ _ _ _ _ _ Point At)
    as (E & b & out & k & Pass & Block & Exit & Jump & Pos & Walk).
  destruct (skipn_cons _ _ _ _ _ (eq_sym Pos)) as (_ & Rest & _).
  split; [exact M|]. split; [exact Locals|]. split; [reflexivity|].
  exists E,(site_label site),(site_rest site),(site_jump site),b,out,(S k).
  repeat (split; [assumption || reflexivity|]). split; [symmetry; exact Rest|].
  eapply InterpPersistence.I.walks_after; [exact Walk| |]; destruct Kind as [->|[q ->]]; reflexivity.
Qed.

Lemma justified_step E ge md c d : checked_module md -> ge_module ge = md -> open_step E ge c d ->
  persists (c_mem c) (c_mem d) -> objects_fit (m_regions (c_mem c)) -> objects_fit (m_regions (c_mem d)) ->
  justified ge md c -> justified ge md d.
Proof.
  intros V G S Keep Fit Fit' (Scope & Facts & Pending).
  destruct S as [c d S|c site xs o m' e Site Args Eff Bind].
  1: destruct S as [c d Next|c q k b Alloc [[Pos _] _]].
  - split; [exact (InterpSingle.next_sinv _ _ _ _ G V Next Keep Fit' Scope)|].
    split; [exact (InterpPersistence.next_inv_fit _ _ _ _ _ G V Fit Next Facts)|].
    exact (InterpDoom.next_dinv _ _ _ _ 0 V Next Keep Fit Fit' Scope Facts Pending).
  - split; [exact (InterpSingle.fresh_sinv _ _ _ _ _ _ V Alloc Keep Scope)|].
    split; [exact (InterpPersistence.alloc_inv_positive _ _ _ _ _ _ _ 0 Alloc Pos Facts)|].
    exact (allocation_pending _ _ _ _ _ _ Alloc Pending).
  - split; [exact (return_scope _ _ _ _ _ _ _ V Site Bind Keep Scope)|].
    split; [exact (return_facts _ _ _ _ _ _ Site Facts)|].
    intro Bad. contradiction Bad. reflexivity.
Qed.

(** The IR and allocated executions share their memory. The IR records
    every binding, while the allocated frame need only agree on names
    that the remaining code may read. *)
Definition open_replay E md ge c l :=
  objects_fit (m_regions (lc_mem l)) /\ freed_empty (m_regions (lc_mem l)) /\
  (checked_module md -> exists state fuel init first,
    starts (layout_of md) (call_function c) (call_arguments c) (call_memory c) fuel init first /\
    open_reachable E ge init state /\ invariant needed (layout_of md) md state l /\ justified ge md state).

Lemma open_replay_start E w md ge c fuel init l : validated md -> plain_module md -> no_dropped_reads md ->
  SelectRuntime.ready w md c ->
  starts (layout_of md) (call_function c) (call_arguments c) (call_memory c) fuel init l -> open_replay E md ge c l.
Proof.
  intros V Plain Reads Ready Start. pose proof Start as (fr & st & Frame & Load & -> & ->).
  destruct (SelectRuntime.ready_at _ _ _ Ready) as [[M _] _].
  destruct (SelectRuntime.initial_regions _ _ _ Ready) as [Fit Empty].
  split; [exact Fit|]. split; [exact Empty|]. intro Valid.
  eexists _, fuel, _, _. split; [exact Start|]. split; [apply rt_refl|]. split.
  - exact (initial needed _ _ _ (call_arguments c,call_arguments c) _ _ [] [] _ _
      (needed_layout md V Plain Reads) V M Frame Load (empty_stack _ _)).
  - exact (justified_entry _ _ _ _ _ _ _ Valid M Frame).
Qed.

(** Once the run has started, we need only know that the function
    that took the first step belongs to the validated module. *)
Lemma open_replay_member E md ge c l next : validated md -> plain_module md -> no_dropped_reads md ->
  program_environment md ge -> In (IFunc (call_function c)) md -> open_replay E md ge c l ->
  open_lstep E ge (layout_of md) l next -> persists (lc_mem l) (lc_mem next) ->
  objects_fit (m_regions (lc_mem next)) -> freed_empty (m_regions (lc_mem next)) -> open_replay E md ge c next.
Proof.
  intros V Plain Reads [G _] M (Before & _ & Old) Step Keep Fit Empty.
  split; [exact Fit|]. split; [exact Empty|]. intro Valid.
  destruct (Old Valid) as (state & fuel & init & first & Start & Run & Link & Facts).
  subst md.
  pose proof Start as (fr & st & Frame & _ & -> & _).
  destruct (open_simulate _ _ _ _ _ V Plain Reads
    (open_history _ _ _ _ _ _ _ _ _ V Plain eq_refl M Frame Run) Link Step) as (d & Move & New).
  eexists d,fuel,_,first. split; [exact Start|]. split; [eapply rt_trans; [exact Run|now apply rt_step]|].
  split; [exact New|].
  assert (A : c_mem state = lc_mem l) by (inversion Link; reflexivity).
  assert (B : c_mem d = lc_mem next) by (inversion New; reflexivity).
  eapply (justified_step _ _ _ _ _ Valid eq_refl Move); rewrite ?A,?B; assumption.
Qed.

Lemma open_replay_step E w md ge c l next : validated md -> plain_module md -> no_dropped_reads md ->
  program_environment md ge -> SelectRuntime.ready w md c -> open_replay E md ge c l ->
  open_lstep E ge (layout_of md) l next -> persists (lc_mem l) (lc_mem next) ->
  objects_fit (m_regions (lc_mem next)) -> freed_empty (m_regions (lc_mem next)) -> open_replay E md ge c next.
Proof.
  intros V Plain Reads Env Ready. destruct (SelectRuntime.ready_at _ _ _ Ready) as [[M _] _].
  exact (open_replay_member E md ge c l next V Plain Reads Env M).
Qed.

(** The file proof records the actual return. The invariant keeps just
    the facts that subsequent instructions need about the same step. *)
Corollary open_replay_import E w md ge c l next site xs o :
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  SelectRuntime.ready w md c -> open_replay LinkedIR.E_boundary md ge c l ->
  open_lstep (LinkedIR.accepted E) ge (layout_of md) l next ->
  LinkedIR.accepted E ge site xs (lc_mem l) o (lc_mem next) ->
  open_lstep E ge (layout_of md) l next /\ open_lstep LinkedIR.E_boundary ge (layout_of md) l next /\
  open_replay LinkedIR.E_boundary md ge c next.
Proof.
  intros V Plain Reads Env Ready Old Move [_ Safe].
  assert (Ok : regions_ok (lc_mem l)) by exact (conj (proj1 Old) (proj1 (proj2 Old))).
  assert (Project : forall F : OpenIR.effect,
    (forall s args r m, LinkedIR.accepted E ge s args (lc_mem l) r m -> F ge s args (lc_mem l) r m) ->
    open_lstep F ge (layout_of md) l next).
  { intros F Sub. destruct Move; [now apply located_core|].
    eapply located_import; [eassumption|eassumption|eassumption|apply Sub; eassumption|eassumption..]. }
  split; [exact (Project E (fun _ _ _ _ h => proj1 h))|].
  pose proof (Project LinkedIR.E_boundary (fun _ _ _ _ h => proj2 h Ok)) as Step.
  destruct (Safe Ok) as [_ _ [Fit Empty] Keep _]. split; [exact Step|].
  exact (open_replay_step _ _ _ _ _ _ _ V Plain Reads Env Ready Old Step Keep Fit Empty).
Qed.

Lemma open_reached_live E w md ge c l : validated md -> plain_module md -> no_dropped_reads md ->
  program_environment md ge -> SelectRuntime.ready w md c -> open_reached E md ge c l ->
  exists state, invariant needed (layout_of md) md state l /\ tracked md state /\ open_ir_reaches E ge c state.
Proof.
  intros V Plain Reads [G _] Ready (fuel & init & first & _ & Start & Path).
  destruct (SelectRuntime.ready_at _ _ _ Ready) as [[M _] _].
  destruct (open_allocated_run _ _ V Plain Reads _ _ _ _ _ _ _ G M Start _ Path) as (d & Run & Inv).
  destruct Start as (fr & st & Frame & _ & -> & _). exists d. split; [exact Inv|].
  split; [exact (open_history _ _ _ _ _ _ _ _ _ V Plain G M Frame Run)|now exists fr,fuel].
Qed.
