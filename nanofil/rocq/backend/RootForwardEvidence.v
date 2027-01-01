(** When a load or store reuses a check from an earlier instruction,
    the machine reads the original pointer instead of the proof name.
    We show that both names hold the same pointer and that the
    [[raw access]] has permission to use it now. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Ops Semantics Validate Runtime
  Machine Dominance Sites Evidence Coverage Walk Steps Identity Invariant Single Persistence Chain Renew Doomed.
From Backend Require Import Located LocatedAllocation LocatedNeed Gimso SelectRep SelectDriver
  SelectTyped SelectLiveness LocatedReplay LocatedReuse.
From Backend Require SelectRuntime LocatedLive.
Import ListNotations.
From Backend Require Import LocatedForward.
From Backend Require RootPush.
Definition forward_at md l := forall b i rest j q x off need p,
  let fr := frame_of (layout_of md) (lc_frame l) in
  fr_doomed fr = None ->
  fr_at fr = Exec b (i::rest) j -> raw_access i = Some (q,x,off,need) ->
  source (fr_fn fr) q p = true ->
  exists ptr, lookup q (fr_env fr) = Some (WPtr ptr) /\
    (needed (fr_fn fr) (fr_at fr) p -> lookup p (fr_env fr) = Some (WPtr ptr)) /\
    access_res (lc_mem l) (raw_address (ptr_addr ptr) off) (ptr_cap ptr)
      (fst (access_size_align x)) need (snd (access_size_align x)) = Some ok.

(** The raw access tells us that the validator ran its check pass.
    We use the same IR frame to recover permission and to identify
    the original pointer. *)
Theorem body_forward md ge l : validated md -> body_history md l ->
  (checked_module md -> objects_fit (m_regions (lc_mem l)) /\ exists state, LocatedLive.invariant needed (layout_of md) md state l /\
    OpenReplay.justified ge md state) -> forward_at md l.
Proof.
  intros V (s & Relation & _) Replay b i rest j q x off need p fr Good At Raw Test.
  assert (Here : In (IFunc (lf_fn (lc_frame l))) md /\ exists D, LocatedLive.ready (lf_fn (lc_frame l)) D (lf_at (lc_frame l))).
  { inversion Relation; subst. split; [assumption|eexists; eassumption]. }
  destruct Here as [InFile [Defined Site]].
  assert (Valid : checked_module md).
  { split; [exact V|]. change (lf_at (lc_frame l) = Exec b (i::rest) j) in At. rewrite At in Site.
    inversion Site as [| |blk k ins Found Reach Suffix Bound Scope]; subst.
    apply existsb_exists. exists (IFunc (lf_fn (lc_frame l))). split; [exact InFile|].
    apply existsb_exists. exists blk. split; [exact (proj1 (find_block_in _ _ _ Found))|].
    apply orb_true_iff. left. apply existsb_exists. exists i. split.
    - destruct (skipn_cons _ _ _ _ _ Suffix) as (N & _). now apply nth_error_In in N.
    - destruct i as [d cls op vs| | | | | | | | | | ]; try reflexivity; try discriminate Raw.
      destruct op; reflexivity || discriminate Raw. }
  destruct (Replay Valid) as (Fit & state & Link & [Running _] & [(_ & _ & Point) _] & _).
  subst fr. destruct Link as [f e st ls why pt cs ds m fuel' D Member Stack Here Names Agree].
  set (ir := mkFrame f e ls why pt).
  change (fr_doomed ir = None) in Good. change (fr_at ir = Exec b (i::rest) j) in At.
  change (running ge md m ir) in Running.
  destruct Point as [Bad|Point]; [exact (False_rect _ (Bad Good))|].
  destruct (permission ge md ir m b i rest j q x off need Valid Running Point Fit Good At Raw)
    as (ptr & Q & Permit).
  destruct Running as [_ [Bad|Scope]]; [contradiction|].
  destruct (same_pointer ge md ir m D b i rest j q x off need p ptr Valid Member Scope Here At Raw Test Q)
    as (Dq & Dp & Pval).
  assert (Use : needed f pt q).
  { apply operand. change (In q (next_uses (fr_at ir))). rewrite At. exact (raw_access_uses _ _ _ _ _ Raw). }
  exists ptr. split; [exact (eq_trans (eq_sym (Agree q (conj Dq Use))) Q)|].
  split; [intro Live; exact (eq_trans (eq_sym (Agree p (conj Dp Live))) Pval)|exact Permit].
Qed.

Theorem current_forward md ge c l : validated md -> plain_module md -> no_dropped_reads md ->
  program_environment md ge -> (In (IFunc (call_function c)) md -> reached md ge c l ->
    checked_module md -> replay md ge c l) -> forall b i rest j q x off need p,
  In (IFunc (call_function c)) md -> reached md ge c l ->
  let fr := frame_of (layout_of md) (lc_frame l) in
  fr_doomed fr = None -> fr_at fr = Exec b (i::rest) j -> raw_access i = Some (q,x,off,need) ->
  source (fr_fn fr) q p = true ->
  exists ptr, lookup q (fr_env fr) = Some (WPtr ptr) /\
    (needed (fr_fn fr) (fr_at fr) p -> lookup p (fr_env fr) = Some (WPtr ptr)) /\
    access_res (lc_mem l) (raw_address (ptr_addr ptr) off) (ptr_cap ptr)
      (fst (access_size_align x)) need (snd (access_size_align x)) = Some ok.
Proof.
  intros V Plain Reads Env Replay b i rest j q x off need p Ready Run.
  refine (body_forward md ge l V (reached_body _ _ _ _ V Plain Reads Env Ready Run) _ b i rest j q x off need p).
  intro Valid. destruct (Replay Ready Run Valid) as (Fit & _ & Witness). split; [exact Fit|].
  destruct (Witness Valid) as (s & fuel & init & first & _ & _ & H). now exists s.
Qed.
