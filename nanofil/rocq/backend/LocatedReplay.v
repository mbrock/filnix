(** A pointer can outlive a call that frees its object. To reuse an
    earlier check, we must still know which object the pointer named.
    We keep the original IR bindings alongside the allocated frame and
    check the current object's bounds after each step.

    A large object can start below the address limit and end above it.
    To cover heap allocations and nonempty argument [[snapshot]]s,
    [allocation_effect] and [promote] will need to guarantee
    `base + req_extent q <= 2^48`.

    A local object ends no higher than the caller's stack pointer.
    To put the whole frame below the limit, [ready] will need to give
    `stack (call_machine c) <= 2^48`.

    When a function returns or frees an object, the object's base
    becomes its new end. Before we allow this change, [initial_regions]
    must give `b <= 2^48` for every registered base, even if the caller
    no longer holds a pointer to it. *)

From Stdlib Require Import List ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Runtime Machine Identity Walk Single Persistence.
From Backend Require Import Located LocatedAllocation LocatedLive LocatedNeed Gimso SelectRep
  SelectDriver SelectLiveness.
From Backend Require SelectRuntime.
Import ListNotations.
Local Open Scope Z_scope.

(** The compiler can reuse a register after the last read. The IR still
    needs the old value to explain a later check. We keep one matching
    IR state and its ordinary reachability proof. Modules without checked
    instructions need no such explanation. *)
Definition replay md ge c l :=
  objects_fit (m_regions (lc_mem l)) /\ freed_empty (m_regions (lc_mem l)) /\
  (checked_module md -> exists state fuel init first,
    starts (layout_of md) (call_function c) (call_arguments c) (call_memory c) fuel init first /\
    reachable ge init state /\ LocatedLive.invariant needed (layout_of md) md state l /\
    sinv ge md state /\ InterpPersistence.I.inv ge md (state,0)).

Definition bases_fit m := forall b r, object_region b (m_regions m) = Some r -> b <= 2^48.

Lemma replay_start w md ge c fuel init l : validated md -> plain_module md -> no_dropped_reads md ->
  SelectRuntime.ready w md c ->
  starts (layout_of md) (call_function c) (call_arguments c) (call_memory c) fuel init l ->
  replay md ge c l /\ (bases_fit (call_memory c) -> bases_fit (lc_mem l)).
Proof.
  intros V Plain Reads Ready Start. pose proof Start as (fr & st & Frame & Load & -> & ->).
  destruct (SelectRuntime.ready_at _ _ _ Ready) as [[M _] _].
  destruct (SelectRuntime.initial_regions _ _ _ Ready) as [Fit Empty].
  split; [|auto]. split; [exact Fit|]. split; [exact Empty|]. intro Valid.
  eexists _, fuel, _, _. split; [exact Start|]. split; [apply rt_refl|]. split.
  - exact (LocatedLive.initial needed _ _ _ (call_arguments c,call_arguments c) _ _ [] [] _ _
      (needed_layout md V Plain Reads) V M Frame Load (empty_stack _ _)).
  - split; [exact (InterpSingle.start_sinv _ _ _ _ _ _ _ Valid M Frame)|].
    exact (InterpPersistence.start_inv _ _ _ _ _ _ _ 0 Valid M Frame).
Qed.

(** Which old checks can we still use after a step? If each object
    keeps its bounds or becomes empty, the IR can still explain the
    earlier checks. Register allocation leaves that memory unchanged. *)
Lemma replay_step w md ge c l next : validated md -> plain_module md -> no_dropped_reads md ->
  program_environment md ge -> SelectRuntime.ready w md c -> replay md ge c l ->
  lstep ge (layout_of md) l next -> persists (lc_mem l) (lc_mem next) ->
  objects_fit (m_regions (lc_mem next)) -> freed_empty (m_regions (lc_mem next)) -> replay md ge c next.
Proof.
  intros V Plain Reads [G _] Ready (BeforeFit & _ & Old) Step Keep Fit Empty.
  split; [exact Fit|]. split; [exact Empty|]. intro Valid.
  destruct (Old Valid) as (state & fuel & init & first & Start & Run & Link & Inv & Facts).
  destruct (SelectRuntime.ready_at _ _ _ Ready) as [[M _] _]. subst md.
  assert (More : forall d, step_rel ge state d -> reachable ge init d)
    by (intros; eapply rt_trans; [exact Run|now apply rt_step]).
  assert (History : forall d, step_rel ge state d -> let top := c_frame d in
    seen (ge_module ge) (fr_fn top) (fr_at top) (fr_env top)).
  { intros d S. destruct Start as (fr & st & Frame & _ & -> & _).
    exists ge,(call_function c),(call_arguments c),fr,(call_memory c),fuel,d. repeat split; auto. }
  destruct (LocatedLive.simulate needed _ ge _ _ _ (needed_layout _ V Plain Reads) V History Link Step)
    as (d & Move & New). exists d,fuel,init,first. split; [exact Start|]. split; [now apply More|].
  split; [exact New|].
  assert (Before : c_mem state = lc_mem l) by (inversion Link; reflexivity).
  assert (After : c_mem d = lc_mem next) by (inversion New; reflexivity).
  rewrite <- Before, <- After in Keep. rewrite <- After in Fit.
  rewrite <- Before in BeforeFit. split.
  - destruct Move; [eapply InterpSingle.next_sinv | eapply InterpSingle.fresh_sinv]; eauto.
  - destruct Move as [a d Move|a q k base Move [[Positive _] _]].
    + exact (InterpPersistence.next_inv_fit _ _ _ _ _ eq_refl Valid BeforeFit Move Facts).
    + exact (InterpPersistence.alloc_inv_positive _ _ _ _ _ _ _ 0 Move Positive Facts).
Qed.

(** A store can change the bytes of an object without changing its
    bounds. The same argument works for a call that just saves a frame. *)
Lemma replay_same w md ge c l next : validated md -> plain_module md -> no_dropped_reads md ->
  program_environment md ge -> SelectRuntime.ready w md c -> replay md ge c l ->
  lstep ge (layout_of md) l next -> m_regions (lc_mem next) = m_regions (lc_mem l) ->
  replay md ge c next /\ (bases_fit (lc_mem l) -> bases_fit (lc_mem next)).
Proof.
  intros V Plain Reads Env Ready Old Step Same. split; [|unfold bases_fit; now rewrite Same].
  apply (replay_step _ _ _ _ _ _ V Plain Reads Env Ready Old Step (persists_same _ _ Same));
    rewrite Same; apply Old.
Qed.

(** A new object may occupy any unused range below the address limit.
    A snapshot can also write the argument values into that range. *)
Lemma replay_grant w md ge c l next q base : validated md -> plain_module md -> no_dropped_reads md ->
  program_environment md ge -> SelectRuntime.ready w md c -> replay md ge c l ->
  lstep ge (layout_of md) l next -> fresh (lc_mem l) q base ->
  0 <= req_extent q -> base + req_extent q <= 2^48 ->
  m_regions (lc_mem next) = m_regions (allocated (lc_mem l) q base) ->
  replay md ge c next /\ (bases_fit (lc_mem l) -> bases_fit (lc_mem next)).
Proof.
  intros V Plain Reads Env Ready Old Step (Range & _ & _ & Free & _) Size End Regions.
  pose proof Old as [Fit [Empty _]]. split.
  - apply (replay_step _ _ _ _ _ _ V Plain Reads Env Ready Old Step).
    + exact (persists_trans _ _ _ (allocated_persists _ q _ Free) (persists_same _ _ Regions)).
    + rewrite Regions. intros b r. cbn [allocated m_regions object_region r_base].
      destruct (base =? b) eqn:E; [|apply Fit]. apply Z.eqb_eq in E. intros [= <-]. cbn [r_end]. lia.
    + rewrite Regions. intros b r. cbn [allocated m_regions object_region r_base].
      destruct (base =? b); [intros [= <-]; discriminate|apply Empty].
  - unfold bases_fit. rewrite Regions. intros Bases b r. cbn [allocated m_regions object_region r_base].
    destruct (base =? b) eqn:E; [apply Z.eqb_eq in E; lia|apply Bases].
Qed.

(** Returning from a function empties the bounds of its locals.
    Freeing a heap object has the same effect on its bounds. Neither
    operation can erase an identity that an earlier check used. *)
Lemma replay_end w md ge c l next : validated md -> plain_module md -> no_dropped_reads md ->
  program_environment md ge -> SelectRuntime.ready w md c -> replay md ge c l -> bases_fit (lc_mem l) ->
  lstep ge (layout_of md) l next -> region_step (lc_mem l) (lc_mem next) -> ids (lc_mem l) (lc_mem next) ->
  replay md ge c next /\ bases_fit (lc_mem next).
Proof.
  intros V Plain Reads Env Ready Old Bases Step Change Ids. pose proof Old as [Fit [Empty _]].
  split.
  - apply (replay_step _ _ _ _ _ _ V Plain Reads Env Ready Old Step (region_ids_persists _ _ Change Ids)).
    + intros b r Found. destruct (Change _ _ Found) as (obj & Was & [->|[_ ->]]); [now apply Fit|].
      exact (conj (proj1 (Fit _ _ Was)) (Bases _ _ Was)).
    + intros b r Found. destruct (Change _ _ Found) as (obj & Was & [->|[_ ->]]); [now apply Empty|reflexivity].
  - intros b r Found. destruct (Change _ _ Found) as (obj & Was & _). exact (Bases _ _ Was).
Qed.

Corollary replay_return w md ge c l next locals : validated md -> plain_module md -> no_dropped_reads md ->
  program_environment md ge -> SelectRuntime.ready w md c -> replay md ge c l -> bases_fit (lc_mem l) ->
  lstep ge (layout_of md) l next -> invalidate_locals locals (lc_mem l) = Some (lc_mem next) ->
  replay md ge c next /\ bases_fit (lc_mem next).
Proof.
  intros V Plain Reads Env Ready Old Bases Step Return.
  exact (replay_end _ _ _ _ _ _ V Plain Reads Env Ready Old Bases Step
    (proj1 (invalidate_locals_kept _ _ _ Return)) (invalidate_locals_ids _ _ _ Return)).
Qed.

(** An external deallocator need not use the interpreter's algorithm.
    It must keep object identities and can end only live heap lifetimes. *)
Definition free_law ge := forall x m m', ge_free ge x m = Some (ok,m') -> lifetime_step m m' /\ ids m m'.

Corollary replay_free w md ge c l next x : validated md -> plain_module md -> no_dropped_reads md ->
  program_environment md ge -> free_law ge -> SelectRuntime.ready w md c -> replay md ge c l ->
  bases_fit (lc_mem l) -> lstep ge (layout_of md) l next -> ge_free ge x (lc_mem l) = Some (ok,lc_mem next) ->
  replay md ge c next /\ bases_fit (lc_mem next).
Proof.
  intros V Plain Reads Env Law Ready Old Bases Step Free. destruct (Law _ _ _ Free) as [Life Ids].
  exact (replay_end _ _ _ _ _ _ V Plain Reads Env Ready Old Bases Step (lifetime_region_step _ _ Life) Ids).
Qed.

Lemma reference_free md globals : free_law (mkGenv md globals InterpRuntime.free).
Proof.
  intros x m m' H. exact (conj (InterpRuntime.free_lifetime _ _ _ _ H) (InterpIdentity.R_free_ids _ _ _ _ H)).
Qed.

Example free_environment : exists ge,
  SelectRuntime.honest SelectRuntime.arena_world SelectRuntime.arena_link /\
  SelectRuntime.ready SelectRuntime.arena_world SelectRuntime.ArenaEntry.md SelectRuntime.ArenaEntry.c /\
  environment_of SelectRuntime.ArenaEntry.md SelectRuntime.arena_link ge /\ free_law ge.
Proof.
  exists (mkGenv SelectRuntime.ArenaEntry.md [] InterpRuntime.free).
  split; [exact SelectRuntime.arena_honest|]. split; [exact SelectRuntime.arena_ready|].
  split; [apply function_environment|apply reference_free].
  { intros n ((g & b & d & [E|[]] & B & I) & _). injection E as <-. destruct B as [<-|[]]. contradiction. }
  split; [reflexivity|].
  split; [contradiction|]. intros x m r m' Bytes Free. unfold LocatedMemory.canonical_memory.
  rewrite (proj1 (InterpRuntime.retention _ _ _ _ Free)). exact Bytes.
Qed.
