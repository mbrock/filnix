(** A function can dereference a pointer that it has
    just loaded. We must justify the new [[lower]] word
    before a second [[check]] can trust its header.

    The caller supplies one property of the original
    shadow storage. Each pointer slot yields either zero
    or a lower word naming an object in the heap. The
    address in the primary word can contain any bits. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Procedure Amd64LoopGuard Amd64LoopAttempt Amd64LoopPointerLoad
  Amd64NativeHeap Amd64PointerReadAttemptState Amd64PointerReadAttemptEntry
  Amd64PointerReadAttempt Amd64AuditWorld Amd64AuditClaims Amd64AuditShadowSpan
  Amd64AuditShadowLayout Amd64AuditShadowWord Amd64AuditShadowSelect.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The lower word in an initial slot

    An absent array yields zero. In an allocated
    array the low bit distinguishes a direct lower
    word from a tagged reference to a [[box]]. Only
    the latter uses the second word of a box. *)

Definition initial_lower w storage base p :=
  let word := initial_entry w storage base p in
  if array_base storage base =? 0 then 0
  else if word mod 2 =? 0 then word
  else read_at S64 (bytes (initial w)) (word-1+8).

Definition shadow_roots w storage :=
  forall base obj p, object_region base (m_regions (objects w)) = Some obj ->
    addr base <= p -> p+8 <= r_end obj -> p mod 8 = 0 ->
    exists c, native_root (objects w) (read_only w) (initial_lower w storage (addr base) p) c.

Lemma same_resolved_lower u v :
  load_input v = load_input u -> resolved_lower u = resolved_lower v.
Proof.
  intro Same. destruct (same_lookup_input _ _ Same) as (Array & Slot & Word).
  unfold load_input in Same. injection Same as Address Base Bytes Map.
  unfold resolved_lower, direct_entry, box_pointer. now rewrite Array, Word, Bytes.
Qed.

Lemma lower_from_storage a w storage v i obj :
  let base := get_reg S64 RCX v in
  let p := get_reg S64 RAX v in
  well_placed a w -> shadow_layout a w storage ->
  intact a w v -> shadow_intact w storage v -> saw_header v ->
  addr i = base -> object_region i (m_regions (objects w)) = Some obj ->
  base <= p -> p+8 <= r_end obj -> p mod 8 = 0 ->
  resolved_lower v = initial_lower w storage base p.
Proof.
  intros base p Layout Metadata Known Stable Header Eq Found Begin End Aligned.
  unfold resolved_lower, initial_lower. cbv zeta.
  pose proof (know_array _ _ _ _ _ _ Layout Metadata Known Eq Found) as Array.
  rewrite Array. fold base. destruct (array_base storage base =? 0) eqn:Zero.
  - reflexivity.
  - assert (Present : has_array v) by (split; [exact Header|now rewrite Array]).
    destruct (array_words _ _ _ v v _ _ Layout Metadata Known Stable eq_refl Present Eq Found Begin End)
      as (Nonzero & _ & Word).
    unfold direct_entry, box_pointer. rewrite Word. fold base p.
    destruct (initial_entry w storage base p mod 2 =? 0) eqn:Tag; [reflexivity|].
    apply Z.eqb_neq in Tag.
    pose proof (tagged_slot _ _ _ Metadata _ _ p Found) as Slot. rewrite Eq in Slot. pose proof (Slot Nonzero Begin End Aligned Tag) as Box.
    rewrite wrap_small.
    + exact (box_preserved _ _ _ _ Stable Box).
    + destruct (box_zone _ _ _ Metadata _ Box) as (Lo & _ & Hi & _).
      change (size_modulus S64) with (2^64). lia.
Qed.

(** ## The value at the primary read

    The lookup has already resolved the lower word
    when the machine reaches the address load. We
    relate the value in [%rsi] to the initial slot of
    the exact object that granted access. *)

Definition fetched_lower a w storage v :=
  let base := get_reg S64 RCX v in
  let p := get_reg S64 RAX v in
  let lower := get_reg S64 RSI v in
  exists root c,
    base = root_word w root /\ pointer_grant a w root p /\
    lower = initial_lower w storage base p /\
    native_root (objects w) (read_only w) lower c.

Lemma resolved_root a w storage k u v :
  well_placed a w -> shadow_layout a w storage -> shadow_roots w storage ->
  shadow_holds a w storage k v -> shadow_ready k = true ->
  load_input v = load_input u -> resolved u v ->
  fetched_lower a w storage v.
Proof.
  intros Layout Metadata Roots (Known & Stable) Ready Input ((Header & _) & Lower).
  destruct (matched_span _ _ _ _ Layout Known Ready) as (root & Base & Grant).
  destruct (pointer_region _ _ _ _ Layout Grant) as (obj & Found & Begin & End & Align).
  rewrite <- Base in Begin. pose proof (root_address _ _ _ Layout (proj1 Grant)) as Eq. rewrite <- Base in Eq.
  assert (Read : saw_header v).
  { unfold load_input in Input. injection Input as Address Same Bytes Map.
    unfold saw_header, accessible, aux_field, effective_address.
    cbn [address_base address_displacement]. now rewrite Same, Map. }
  specialize (Roots _ _ (get_reg S64 RAX v) Found) as Init. rewrite Eq in Init. destruct (Init Begin End Align) as (c & Root).
  rewrite (same_resolved_lower _ _ Input),
    (lower_from_storage _ _ _ _ _ _ Layout Metadata (proj1 Known) Stable Read Eq Found Begin End Align)
    in Lower.
  exists root,c. split; [exact Base|]. split; [exact Grant|].
  split; [exact Lower|]. now rewrite Lower.
Qed.

Lemma fetched_arrival rt hs entry code s first cx b index n v a w storage k :
  well_placed a w -> shadow_layout a w storage -> shadow_roots w storage ->
  shadow_holds a w storage k v -> shadow_ready k = true ->
  placed_at code first (read_region cx b index) ->
  read_entry code entry first AddressPart ->
  arrives rt hs entry code s n (first+15)%nat v ->
  fetched_lower a w storage v.
Proof.
  intros Layout Metadata Roots Known Ready Here Entry Seen.
  destruct (part_arrival rt hs entry code s first cx b index AddressPart n v Here Entry Seen)
    as (j & u & _ & _ & Input & Path & _).
  exact (resolved_root _ _ _ _ _ _ Layout Metadata Roots Known Ready Input Path).
Qed.
