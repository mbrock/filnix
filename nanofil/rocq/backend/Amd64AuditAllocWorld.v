(** The machine can gain mappings when the allocator
    returns. We lift the original [[object]] headers to
    this larger memory and construct a world in which the
    ordinary AMD64 audit can check subsequent instructions.
    The input registers of this world are logical names
    for values, including the new base. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Checks Amd64NativeHeap Amd64AuditWorld Amd64AuditAlloc Amd64AuditAllocFresh.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Existing mappings

    The helper keeps each byte of a header along with
    its mapping. The old comparisons and flag tests thus
    see the same inputs after the allocation. *)

Lemma allocation_preserves a w e :
  well_placed a w -> intact a w (before_alloc e) -> allocation_result a w e ->
  extends_intact a w (after_alloc e).
Proof.
  intros Layout Before Done. destruct (intact_extends _ _ _ Before) as [Map Headers Ret Safe].
  constructor.
  - intros x Mapped. apply (alloc_mapping _ _ _ Done x), Map, Mapped.
  - intros b reg Here x At. rewrite (alloc_keep_objects _ _ _ Done _ _ Here x ltac:(lia)).
    exact (Headers _ _ Here _ At).
  - intros x At. pose proof (stack_extent _ _ Layout).
    rewrite (alloc_keep_stack _ _ _ Done x ltac:(lia)). now apply Ret.
  - intros b reg Here Protected x At.
    rewrite (alloc_keep_objects _ _ _ Done _ _ Here x ltac:(lia)).
    exact (Safe _ _ Here Protected _ At).
Qed.

Lemma access_grows v t z p :
  maps_grow v t -> accessible z p v = true -> accessible z p t = true.
Proof.
  unfold accessible. rewrite !all_mapped_spec.
  intros Map Here i Range. apply Map, Here, Range.
Qed.

Lemma extended_headers a w t :
  well_placed a w -> extends_intact a w t ->
  represents_headers (objects w) (read_only w) t.
Proof.
  intros Layout [Map Same _ _] b reg Here.
  specialize (Same _ _ Here).
  assert (Upper : read_at S64 (bytes t) (addr b-16) = read_at S64 (bytes (initial w)) (addr b-16)).
  { apply read_at_agree. intros i Range. apply Same. cbn in Range. lia. }
  assert (Flags : read_at S8 (bytes t) (addr b-2) = read_at S8 (bytes (initial w)) (addr b-2)).
  { apply read_at_agree. intros i Range. apply Same. cbn in Range. lia. }
  assert (Aux : read_at S64 (bytes t) (addr b-8) = read_at S64 (bytes (initial w)) (addr b-8)).
  { apply read_at_agree. intros i Range. apply Same. cbn in Range. lia. }
  destruct (entry_headers _ _ Layout _ _ Here) as [Lower Range End Value FlagsAt Live Readonly Freed]. constructor; try assumption.
  - exact (access_grows _ _ _ _ Map End).
  - cbn [bytes set_reg]. now rewrite Upper.
  - exact (access_grows _ _ _ _ Map FlagsAt).
  - cbn [bytes set_reg]. now rewrite Flags.
  - cbn [bytes set_reg]. now rewrite Flags.
  - exact (access_grows _ _ _ _ Map aux_mapped).
  - cbn [bytes set_reg]. now rewrite Aux.
Qed.

(** ## Registers and roots

    We reserve [%rax] as the logical name of the new root.
    A function that already uses it for a caller root
    cannot use this allocation checker. *)

Lemma enlarged_input w e r :
  r <> RAX ->
  get_reg S64 r (initial (enlarged_world w e)) = get_reg S64 r (initial w).
Proof.
  intro Other. unfold get_reg. cbn [enlarged_world initial enlarged_initial regs].
  now rewrite gpr_eqb_neq.
Qed.

Lemma enlarged_result a w e :
  allocation_result a w e -> root_word (enlarged_world w e) RAX = allocation_base e.
Proof.
  intro Done. change (wrap S64 (allocation_base e) = allocation_base e).
  apply wrap_small. pose proof (allocation_small _ _ _ Done).
  change (size_modulus S64) with (2 ^ 64). lia.
Qed.

Lemma enlarged_authority w e r :
  r <> RAX -> authority (enlarged_world w e) r = authority w r.
Proof.
  intro Other. cbn [enlarged_world authority]. now rewrite gpr_eqb_neq.
Qed.

Lemma enlarged_read_only w e b :
  b <> allocation_id w e -> read_only (enlarged_world w e) b = read_only w b.
Proof.
  intro Other. cbn [enlarged_world read_only]. now rewrite (proj2 (oid_eqb_neq _ _) Other).
Qed.

Lemma enlarged_root a w e b c :
  allocation_result a w e -> native_root (objects w) (read_only w) b c ->
  native_root (enlarged_heap w e) (read_only (enlarged_world w e)) b c.
Proof.
  intros Done [|base reg Here]; [constructor|].
  rewrite <- (enlarged_read_only w e base (older_distinct _ _ _ _ _ Done Here)).
  exact (RegionRoot _ _ _ _ (enlarged_old _ _ _ _ _ Done Here)).
Qed.

Lemma enlarged_headers a w e :
  well_placed a w -> intact a w (before_alloc e) -> allocation_result a w e ->
  represents_headers (enlarged_heap w e) (read_only (enlarged_world w e))
    (initial (enlarged_world w e)).
Proof.
  intros Layout Before Done b reg Here.
  destruct (enlarged_cases _ _ _ _ _ Done Here) as [[-> ->]|[Other Old]].
  - cbn [enlarged_world read_only]. rewrite oid_eqb_refl.
    destruct (alloc_header _ _ _ Done). constructor; assumption.
  - rewrite (enlarged_read_only _ _ _ Other).
    destruct (extended_headers _ _ _ Layout (allocation_preserves _ _ _ Layout Before Done)
      _ _ Old). constructor; assumption.
Qed.

(** ## The new world

    Each older object keeps its region and read-only bit.
    The allocator's own object is live, writable and
    disjoint from the same stack and thread record. *)

Theorem allocation_layout a w e :
  well_placed a w -> intact a w (before_alloc e) -> allocation_result a w e ->
  ~ In RAX (root_registers a) ->
  well_placed (enlarged_bounds a) (enlarged_world w e).
Proof.
  intros Layout Before Done Free. pose proof (allocation_extent e).
  constructor.
  - exact (stack_extent _ _ Layout).
  - exact (stack_top _ _ Layout).
  - exact (thread_top _ _ Layout).
  - exact (distinct_areas _ _ Layout).
  - intros b obj Here. destruct (enlarged_cases _ _ _ _ _ Done Here) as [[-> ->]|[_ Old]].
    + change (Z.max (allocation_base e) (allocation_limit e) <= sp w - stack_depth a \/
        sp w + 8 <= allocation_base e - 16).
      pose proof (alloc_stack _ _ _ Done). lia.
    + exact (frames_apart _ _ Layout _ _ Old).
  - intros b obj Here. destruct (enlarged_cases _ _ _ _ _ Done Here) as [[-> ->]|[_ Old]].
    + change (Z.max (allocation_base e) (allocation_limit e) <= thread w \/
        thread w + 24 <= allocation_base e - 16).
      pose proof (alloc_thread _ _ _ Done). lia.
    + exact (threads_apart _ _ Layout _ _ Old).
  - exact (enlarged_apart _ _ _ Layout Done).
  - intros b obj Here. destruct (enlarged_cases _ _ _ _ _ Done Here) as [[-> ->]|[_ Old]].
    + exact (proj2 (alloc_address _ _ _ Done)).
    + exact (small_objects _ _ Layout _ _ Old).
  - exact (enlarged_headers _ _ _ Layout Before Done).
  - intros r [<-|Old].
    + rewrite (enlarged_result _ _ _ Done).
      pose proof (RegionRoot _ (read_only (enlarged_world w e)) _ _ (enlarged_new w e))
        as Fresh.
      cbn [enlarged_world read_only] in Fresh. rewrite oid_eqb_refl in Fresh. exact Fresh.
    + assert (Other : r <> RAX) by (intros ->; contradiction).
      unfold root_word. rewrite (enlarged_input _ _ _ Other), (enlarged_authority _ _ _ Other).
      exact (enlarged_root _ _ _ _ _ Done (entry_roots _ _ Layout _ Old)).
Qed.
