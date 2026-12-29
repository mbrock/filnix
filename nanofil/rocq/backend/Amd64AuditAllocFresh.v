(** The allocator's new object has a fresh identity.
    We prove that its rounded payload satisfies the IR
    allocation rule, that the new table preserves every
    old region and that no old [[capability]] gains access
    to the new object. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Checks
  Amd64NativeHeap Amd64AuditWorld Amd64AuditAlloc.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The new interval

    An allocation includes a header even when its size is
    zero. We use both ends of the interval when comparing
    it with the older objects, including freed ones. *)

Lemma allocation_extent e :
  allocation_start e <= allocation_base e - 16 /\ allocation_base e <= allocation_limit e.
Proof.
  unfold allocation_start, allocation_limit, allocation_request, heap_req.
  cbn [req_align req_extent]. pose proof (get_reg_range S64 RSI (before_alloc e)).
  assert (0 <= (get_reg S64 RSI (before_alloc e) + 15) / 16) by (apply Z.div_pos; lia).
  lia.
Qed.

Lemma allocation_small a w e :
  allocation_result a w e -> 16 <= allocation_base e < 2 ^ 48.
Proof. intro Done. exact (lower_range _ _ _ _ (alloc_header _ _ _ Done)). Qed.

Lemma allocation_unused a w e :
  allocation_result a w e ->
  object_region (allocation_id w e) (m_regions (objects w)) = None.
Proof.
  intro Done. destruct (object_region _ _) as [old|] eqn:Here; [|reflexivity].
  pose proof (alloc_separate _ _ _ Done _ _ Here).
  pose proof (allocation_extent e). cbn [addr allocation_id new_id] in *; lia.
Qed.

Lemma cleared_unchanged a w e b old x :
  allocation_result a w e -> object_region b (m_regions (objects w)) = Some old ->
  addr b - 16 <= x < Z.max (addr b) (r_end old) ->
  m_bytes (cleared_heap w e) x = m_bytes (objects w) x /\
  m_aux (cleared_heap w e) x = m_aux (objects w) x.
Proof.
  intros Done Here Range.
  assert (Miss : fresh_byte e x = false).
  { unfold fresh_byte. rewrite andb_false_iff, Z.leb_gt, Z.ltb_ge.
    pose proof (alloc_separate _ _ _ Done _ _ Here).
    pose proof (allocation_extent e). lia. }
  cbn [cleared_heap m_bytes m_aux]. now rewrite Miss.
Qed.

Lemma allocation_misses a w e b old : allocation_result a w e ->
  object_region b (m_regions (objects w)) = Some old ->
  collision (allocation_request e) (allocation_base e) old = false.
Proof.
  intros Done Here. unfold collision, r_base. rewrite (proj1 (lookup_id _ _ _ Here)).
  rewrite orb_false_iff, andb_false_iff, Z.eqb_neq, !Z.ltb_ge.
  pose proof (alloc_separate _ _ _ Done _ _ Here). pose proof (allocation_extent e).
  unfold allocation_limit in *. lia.
Qed.

Theorem allocation_fresh a w e :
  allocation_result a w e ->
  fresh (cleared_heap w e) (allocation_request e) (allocation_base e).
Proof.
  intro Done. pose proof (allocation_extent e).
  pose proof (alloc_address _ _ _ Done) as Bounds.
  pose proof (allocation_small _ _ _ Done).
  split; [lia|]. split; [exact (alloc_aligned_base _ _ _ Done)|].
  split; [unfold allocation_limit in Bounds; lia|].
  intros b old Here _ Hit. rewrite (allocation_misses _ _ _ _ _ Done Here) in Hit. discriminate.
Qed.

(** ## Extending the region table

    The new region comes first in the list. A lookup
    with any other base must return exactly the result
    it returned before the call. *)

Lemma enlarged_lookup w e b :
  object_region b (m_regions (enlarged_heap w e)) =
  if oid_eqb (allocation_id w e) b then Some (allocation_region w e)
  else object_region b (map (retire (allocation_request e) (allocation_base e)) (m_regions (objects w))).
Proof. reflexivity. Qed.

Lemma allocation_tail a w e b : allocation_result a w e ->
  object_region b (map (retire (allocation_request e) (allocation_base e)) (m_regions (objects w))) =
  object_region b (m_regions (objects w)).
Proof.
  intro Done. rewrite lookup_retire. destruct (object_region _ _) as [r|] eqn:E; [|reflexivity].
  cbn [option_map]. unfold retire, victim. rewrite (allocation_misses _ _ _ _ _ Done E).
  destruct (r_kind r), (r_life r); reflexivity.
Qed.

Lemma enlarged_new w e :
  object_region (allocation_id w e) (m_regions (enlarged_heap w e)) = Some (allocation_region w e).
Proof. rewrite enlarged_lookup. now rewrite oid_eqb_refl. Qed.

Lemma enlarged_cases a w e b obj : allocation_result a w e ->
  object_region b (m_regions (enlarged_heap w e)) = Some obj ->
  (b = allocation_id w e /\ obj = allocation_region w e) \/
  (b <> allocation_id w e /\ object_region b (m_regions (objects w)) = Some obj).
Proof.
  intro Done. rewrite enlarged_lookup, (allocation_tail _ _ _ _ Done). destruct (oid_eqb (allocation_id w e) b) eqn:Eq.
  - apply oid_eqb_eq in Eq. intro Here. injection Here as <-. left. now split.
  - apply oid_eqb_neq in Eq. intro Here. right. split; congruence.
Qed.

Lemma older_distinct a w e b obj :
  allocation_result a w e -> object_region b (m_regions (objects w)) = Some obj ->
  b <> allocation_id w e.
Proof.
  intros Done Here ->. rewrite (allocation_unused _ _ _ Done) in Here. discriminate.
Qed.

Lemma enlarged_old a w e b obj :
  allocation_result a w e -> object_region b (m_regions (objects w)) = Some obj ->
  object_region b (m_regions (enlarged_heap w e)) = Some obj.
Proof.
  intros Done Here. rewrite enlarged_lookup, (allocation_tail _ _ _ _ Done).
  assert (Ne : allocation_id w e <> b) by
    (apply not_eq_sym; exact (older_distinct _ _ _ _ _ Done Here)).
  now rewrite (proj2 (oid_eqb_neq _ _) Ne).
Qed.

Lemma enlarged_apart a w e :
  well_placed a w -> allocation_result a w e -> separate_objects (enlarged_heap w e).
Proof.
  intros Layout Done b obj other reg Left Right Different.
  destruct (enlarged_cases _ _ _ _ _ Done Left) as [[-> ->]|[_ Old]];
    destruct (enlarged_cases _ _ _ _ _ Done Right) as [[-> ->]|[_ Old']].
  - contradiction.
  - pose proof (alloc_separate _ _ _ Done _ _ Old').
    cbn [allocation_region r_end addr allocation_id new_id]. pose proof (allocation_extent e). lia.
  - pose proof (alloc_separate _ _ _ Done _ _ Old).
    cbn [allocation_region r_end addr allocation_id new_id]. pose proof (allocation_extent e). lia.
  - exact (objects_apart _ _ Layout _ _ _ _ Old Old' Different).
Qed.

(** ## Existing authority

    Every registered caller root denotes either a null
    capability or an old object. The result of every access
    check through such a root remains the same. *)

Theorem old_access_unchanged a w e r p n need alignment :
  well_placed a w -> allocation_result a w e -> In r (root_registers a) ->
  access_res (enlarged_heap w e) p (authority w r) n need alignment =
  access_res (objects w) p (authority w r) n need alignment.
Proof.
  intros Layout Done Root.
  destruct (entry_roots _ _ Layout _ Root) as [|b obj Old]; [reflexivity|].
  pose proof (enlarged_old _ _ _ _ _ Done Old) as Same.
  unfold object_cap. destruct (read_only w b); unfold access_res, cap_access_res;
    now rewrite Old, Same.
Qed.

Theorem old_root_cannot_reach_allocation a w e r p n need alignment :
  well_placed a w -> allocation_result a w e -> In r (root_registers a) ->
  allocation_base e <= p < allocation_limit e -> 0 < n ->
  access_res (enlarged_heap w e) p (authority w r) n need alignment <> Some ok.
Proof.
  intros Layout Done Root Range Positive.
  rewrite (old_access_unchanged _ _ _ _ _ _ _ _ Layout Done Root).
  destruct (entry_roots _ _ Layout _ Root) as [|b obj Old]; [discriminate|].
  assert (Miss : (addr b <=? p) && (p + n <=? r_end obj) = false).
  { rewrite andb_false_iff, !Z.leb_gt.
    pose proof (alloc_separate _ _ _ Done _ _ Old). pose proof (allocation_extent e). lia. }
  unfold object_cap. destruct (read_only w b); unfold access_res, cap_access_res;
    rewrite Old, Miss; discriminate.
Qed.
