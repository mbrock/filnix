(** We prove that a call to [free] preserves the
    caller's objects. The released [[region]] still
    has a readable header. Its aliases keep their
    original base address, which now names an empty
    interval. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Checks Amd64Flow Amd64Procedure Amd64LoopAttempt
  Amd64NativeHeap Amd64Poll Amd64AuditWorld Amd64AuditState Amd64AuditTransfer
  Amd64AuditRegisters Amd64AuditClaims Amd64AuditCheck Amd64AuditAlloc
  Amd64AuditAllocFresh Amd64AuditAllocWorld
  Amd64AuditAllocOriginal Amd64Release.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The new region table

    The region at the front of the table has changed.
    Every other lookup into the table returns exactly
    what it returned before allocation. *)

Lemma released_lookup w e b :
  object_region b (m_regions (released_heap w e)) =
  if oid_eqb (allocation_id w e) b then Some (released_region w e)
  else object_region b (map (retire (allocation_request e) (allocation_base e)) (m_regions (objects w))).
Proof. reflexivity. Qed.

Lemma released_cases a w e b obj : allocation_result a w e ->
  object_region b (m_regions (released_heap w e)) = Some obj ->
  (b = allocation_id w e /\ obj = released_region w e) \/
  (b <> allocation_id w e /\ object_region b (m_regions (objects w)) = Some obj).
Proof.
  intro Done. rewrite released_lookup, (allocation_tail _ _ _ _ Done). destruct (oid_eqb (allocation_id w e) b) eqn:Eq.
  - apply oid_eqb_eq in Eq. intro Here. injection Here as <-. left. now split.
  - apply oid_eqb_neq in Eq. intro Here. right. split; congruence.
Qed.

Lemma released_old a w e b obj :
  allocation_result a w e -> object_region b (m_regions (objects w)) = Some obj ->
  object_region b (m_regions (released_heap w e)) = Some obj.
Proof.
  intros Done Here. rewrite released_lookup, (allocation_tail _ _ _ _ Done).
  pose proof (older_distinct _ _ _ _ _ Done Here) as Diff.
  now rewrite (proj2 (oid_eqb_neq _ _) (not_eq_sym Diff)).
Qed.

Lemma released_shrinks w e b obj :
  object_region b (m_regions (released_heap w e)) = Some obj ->
  exists reg, object_region b (m_regions (enlarged_heap w e)) = Some reg /\ r_end obj <= r_end reg.
Proof.
  rewrite released_lookup, enlarged_lookup.
  destruct (oid_eqb (allocation_id w e) b) eqn:Eq; intro Here.
  - injection Here as <-. exists (allocation_region w e). split; [reflexivity|].
    exact (proj2 (allocation_extent e)).
  - exists obj. rewrite Here. split; [reflexivity|lia].
Qed.

(** ## The callers' bytes

    Every old object lies outside the header of the fresh
    one. This includes the headers of objects the caller
    had already released. *)

Lemma release_stack a w e v t :
  allocation_result a w e -> release_result w e v t ->
  forall x, sp w - stack_depth a <= x < sp w + 8 -> bytes t x = bytes v x.
Proof.
  intros Done Result x Range. apply (release_outside _ _ _ _ Result).
  pose proof (alloc_stack _ _ _ Done). pose proof (allocation_extent e). lia.
Qed.

Lemma release_separate a w e v t :
  allocation_result a w e -> release_result w e v t ->
  forall b obj, object_region b (m_regions (objects w)) = Some obj ->
  forall x, addr b - 16 <= x < Z.max (addr b) (r_end obj) -> bytes t x = bytes v x.
Proof.
  intros Done Result b obj Region x Range. apply (release_outside _ _ _ _ Result).
  pose proof (alloc_separate _ _ _ Done _ _ Region). pose proof (allocation_extent e). lia.
Qed.

Theorem release_intact a w e v t :
  well_placed a w -> allocation_result a w e ->
  extends_intact a w v -> release_result w e v t -> extends_intact a w t.
Proof.
  intros Layout Done [Map Headers Ret Safe] Result.
  pose proof (release_separate _ _ _ _ _ Done Result) as Same.
  constructor.
  - intros x Here. rewrite (release_mapping _ _ _ _ Result). exact (Map x Here).
  - intros b reg Here x At. rewrite (Same _ _ Here x ltac:(lia)). exact (Headers _ _ Here _ At).
  - intros x At. pose proof (stack_extent _ _ Layout).
    rewrite (release_stack _ _ _ _ _ Done Result x ltac:(lia)). exact (Ret _ At).
  - intros b reg Here Protected x At. rewrite (Same _ _ Here x ltac:(lia)).
    exact (Safe _ _ Here Protected _ At).
Qed.

(** ## The new heap

    The new interval fits inside its previous extent.
    The original layout therefore suffices for the
    stack, the thread record and every pair of objects. *)

Lemma released_root w e ro b c :
  native_root (enlarged_heap w e) ro b c ->
  native_root (released_heap w e) ro b c.
Proof.
  intros [|base reg Here]; [constructor|].
  rewrite enlarged_lookup in Here. destruct (oid_eqb (allocation_id w e) base) eqn:Eq.
  - apply RegionRoot with (released_region w e). now rewrite released_lookup, Eq.
  - apply RegionRoot with reg. now rewrite released_lookup, Eq.
Qed.

Theorem release_layout a w e v t : allocation_result a w e ->
  well_placed a w -> well_placed (enlarged_bounds a) (enlarged_world w e) ->
  extends_intact a w t -> release_result w e v t ->
  well_placed (enlarged_bounds a) (released_world w e t).
Proof.
  intros Done Original Layout Safe Result. constructor.
  - exact (stack_extent _ _ Layout).
  - exact (stack_top _ _ Layout).
  - exact (thread_top _ _ Layout).
  - exact (distinct_areas _ _ Layout).
  - intros b reg Here. destruct (released_shrinks _ _ _ _ Here) as (obj & Old & Smaller).
    pose proof (frames_apart _ _ Layout _ _ Old).
    change (sp (released_world w e t)) with (sp (enlarged_world w e)). lia.
  - intros b reg Here. destruct (released_shrinks _ _ _ _ Here) as (obj & Old & Smaller).
    pose proof (threads_apart _ _ Layout _ _ Old).
    change (thread (released_world w e t)) with (thread (enlarged_world w e)). lia.
  - intros b reg d obj Here Other Apart.
    destruct (released_shrinks _ _ _ _ Here) as (left & Found & Smaller).
    destruct (released_shrinks _ _ _ _ Other) as (right & Found' & Smaller').
    pose proof (objects_apart _ _ Layout _ _ _ _ Found Found' Apart). lia.
  - intros b reg Here. destruct (released_shrinks _ _ _ _ Here) as (obj & Old & Smaller).
    pose proof (small_objects _ _ Layout _ _ Old). lia.
  - intros b obj Here. destruct (released_cases _ _ _ _ _ Done Here) as [[-> ->]|[Other Old]].
    + change (read_only (released_world w e t)) with (read_only (enlarged_world w e)).
      cbn [enlarged_world read_only]. rewrite oid_eqb_refl.
      destruct (release_header _ _ _ _ Result). constructor; assumption.
    + change (read_only (released_world w e t)) with (read_only (enlarged_world w e)).
      rewrite (enlarged_read_only _ _ _ Other).
      destruct (extended_headers _ _ _ Original Safe _ _ Old). constructor; assumption.
  - intros r Root. exact (released_root _ _ _ _ _ (entry_roots _ _ Layout _ Root)).
Qed.
