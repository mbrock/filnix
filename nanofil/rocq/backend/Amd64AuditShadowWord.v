(** We prove that the metadata reads in an ordinary
    pointer load address the correct array and [[box]].
    The array comes from the [[aux]] field of the object
    whose root justified the primary read. The box comes
    from the tag in that array at the same byte offset
    as the primary word.

    We calculate both addresses as unbounded integers
    and prove they fit in the machine address space.
    Permission to read a word is independent of whether
    all its bytes are mapped. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64NativeHeader Amd64NativeHeap Amd64Aux Amd64LoopPointerLoad
  Amd64PointerReadAttemptState Amd64AuditWorld Amd64AuditShadowSpan
  Amd64AuditShadowLayout.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The array word

    The lookup uses the same primary address and lower
    word up to both metadata reads. The ordinary audit
    protects the header. The additional shadow invariant
    protects the array words that carry box tags. *)

Lemma know_array a w storage v i obj :
  well_placed a w -> shadow_layout a w storage -> intact a w v ->
  addr i = get_reg S64 RCX v -> object_region i (m_regions (objects w)) = Some obj ->
  array_pointer v = array_base storage (get_reg S64 RCX v).
Proof.
  intros Layout Metadata Kept Eq Found. rewrite <- Eq.
  rewrite <- (initial_array _ _ _ Metadata _ _ Found).
  unfold array_pointer, aux_word, aux_field, aux_address, effective_address.
  cbn [address_base address_displacement]. rewrite <- Eq.
  pose proof (header_bounds _ _ _ _ Layout Found) as Range.
  rewrite wrap_small by (unfold size_modulus; cbn; lia).
  replace (get_reg S64 RCX v + -8) with (get_reg S64 RCX v - 8) by lia.
  f_equal. apply read_at_agree. intros off Inside.
  apply (proj2 (keep_headers _ _ _ _ Kept) _ _ Found). cbn in Inside. lia.
Qed.

Lemma same_lookup_input u v :
  load_input v = load_input u ->
  array_pointer u = array_pointer v /\
  slot_pointer u = slot_pointer v /\ entry_word u = entry_word v.
Proof.
  unfold load_input. intro Same. injection Same as Address Base Bytes Map.
  unfold entry_word, slot_pointer, slot_delta, array_pointer, aux_word, aux_field.
  unfold effective_address. cbn [address_base address_displacement].
  now rewrite Address, Base, Bytes.
Qed.

Lemma array_words a w storage u v i obj :
  let base := get_reg S64 RCX v in
  let p := get_reg S64 RAX v in
  well_placed a w -> shadow_layout a w storage -> intact a w v ->
  shadow_intact w storage v -> load_input v = load_input u -> has_array u ->
  addr i = base -> object_region i (m_regions (objects w)) = Some obj ->
  base <= p -> p+8 <= r_end obj ->
  array_base storage base <> 0 /\
  slot_pointer u = shadow_slot storage base p /\
  entry_word u = initial_entry w storage base p.
Proof.
  intros base p Layout Metadata Kept Stable Same [_ Present] Eq Found Begin End.
  destruct (same_lookup_input _ _ Same) as (Array & Slot & Word).
  rewrite Array, (know_array _ _ _ _ _ _ Layout Metadata Kept Eq Found) in Present.
  apply Z.eqb_neq in Present. split; [exact Present|].
  assert (Exact : slot_pointer v = shadow_slot storage base p).
  { unfold slot_pointer. rewrite (know_array _ _ _ _ _ _ Layout Metadata Kept Eq Found).
    change (wrap S64 (shadow_slot storage base p) = shadow_slot storage base p).
    fold base in Present. rewrite <- Eq in Present, Begin |- *.
    apply wrap_small. pose proof (slot_bounds _ _ _ _ _ _ Metadata Found Present Begin End).
    change (size_modulus S64) with (2^64). lia. }
  split; [now rewrite Slot|]. rewrite Word. unfold entry_word. rewrite Exact.
  fold base in Present. rewrite <- Eq in Present, Begin |- *. exact (slot_preserved _ _ _ _ _ _ Stable Found Present Begin End).
Qed.

(** ## Two permitted addresses

    A direct entry needs only the array read. An odd
    entry also selects the second word of a specific
    box allocated at entry. Neither case can authorize
    a different word in the same metadata area. *)

Definition metadata_source w storage base p part target :=
  match part with
  | ArrayPart => target = shadow_slot storage base p
  | BoxPart =>
      let word := initial_entry w storage base p in
      word mod 2 <> 0 /\ allocated_box storage (word-1) /\ target = word-1+8
  | _ => False
  end.

Definition metadata_authorized a w storage v part :=
  let base := get_reg S64 RCX v in
  let p := get_reg S64 RAX v in
  exists root,
    base = root_word w root /\ pointer_grant a w root p /\
    array_base storage base <> 0 /\
    metadata_source w storage base p part (read_operand part v).

Lemma array_authorized a w storage u v root :
  well_placed a w -> shadow_layout a w storage -> intact a w v ->
  shadow_intact w storage v -> load_input v = load_input u -> has_array u ->
  get_reg S64 RCX v = root_word w root -> pointer_grant a w root (get_reg S64 RAX v) ->
  read_operand ArrayPart v = slot_pointer u ->
  metadata_authorized a w storage v ArrayPart.
Proof.
  intros Layout Metadata Kept Stable Same Array Root Grant Target.
  destruct (pointer_region _ _ _ _ Layout Grant) as (obj & Found & Begin & End & _).
  rewrite <- Root in Begin. pose proof (root_address _ _ _ Layout (proj1 Grant)) as Eq. rewrite <- Root in Eq.
  destruct (array_words _ _ _ _ _ _ _ Layout Metadata Kept Stable Same Array Eq Found Begin End)
    as (Present & Slot & _).
  exists root. split; [exact Root|]. split; [exact Grant|]. split; [exact Present|].
  exact (eq_trans Target Slot).
Qed.

Lemma box_authorized a w storage u v root :
  well_placed a w -> shadow_layout a w storage -> intact a w v ->
  shadow_intact w storage v -> load_input v = load_input u -> has_box u ->
  get_reg S64 RCX v = root_word w root -> pointer_grant a w root (get_reg S64 RAX v) ->
  read_operand BoxPart v = box_pointer u ->
  metadata_authorized a w storage v BoxPart.
Proof.
  intros Layout Metadata Kept Stable Same [[Array _] Tagged] Root Grant Target.
  destruct (pointer_region _ _ _ _ Layout Grant) as (obj & Found & Begin & End & Align).
  rewrite <- Root in Begin. pose proof (root_address _ _ _ Layout (proj1 Grant)) as Eq. rewrite <- Root in Eq.
  destruct (array_words _ _ _ _ _ _ _ Layout Metadata Kept Stable Same Array Eq Found Begin End)
    as (Present & _ & Word).
  unfold direct_entry in Tagged. rewrite Word in Tagged. apply Z.eqb_neq in Tagged.
  specialize (tagged_slot _ _ _ Metadata _ _ (get_reg S64 RAX v) Found) as Tag. rewrite Eq in Tag. pose proof (Tag Present Begin End Align Tagged) as Box.
  exists root. split; [exact Root|]. split; [exact Grant|]. split; [exact Present|].
  split; [exact Tagged|]. split; [exact Box|]. rewrite Target. unfold box_pointer.
  rewrite Word. apply wrap_small.
  destruct (box_zone _ _ _ Metadata _ Box) as (Lo & _ & Hi & _).
  change (size_modulus S64) with (2^64). lia.
Qed.

Theorem metadata_inside a w storage v part :
  let target := read_operand part v in
  well_placed a w -> shadow_layout a w storage ->
  metadata_authorized a w storage v part ->
  0 <= target /\ target+8 <= 2^48 /\
  forall x, target <= x < target+8 -> shadow_byte w storage x.
Proof.
  intros target Layout Metadata (root & Base & Grant & Present & Source).
  destruct (pointer_region _ _ _ _ Layout Grant) as (obj & Found & Begin & End & _).
  rewrite <- Base in Begin. fold target in Source. pose proof (root_address _ _ _ Layout (proj1 Grant)) as Eq. rewrite <- Base in Eq. rewrite <- Eq in Present, Begin, Source.
  destruct part; cbn [metadata_source] in Source; try contradiction.
  - rewrite Source.
    destruct (slot_bounds _ _ _ _ _ _ Metadata Found Present Begin End) as (Lo & Hi).
    split; [exact Lo|]. split; [exact Hi|]. intros x Inside.
    left. exists (root_id w root),obj. split; [exact Found|]. split; [exact Present|].
    unfold shadow_slot in Inside. unfold shadow_extent. lia.
  - destruct Source as (_ & Box & ->).
    destruct (box_zone _ _ _ Metadata _ Box) as (Lo & _ & Hi & _).
    split; [lia|]. split; [lia|]. intros x Inside.
    right. eexists. split; [exact Box|]. lia.
Qed.

Lemma metadata_initial_word w storage v part :
  let target := read_operand part v in
  (forall x, target <= x < target+8 -> shadow_byte w storage x) ->
  shadow_intact w storage v ->
  read_at S64 (bytes v) target = read_at S64 (bytes (initial w)) target.
Proof.
  intros target Inside Stable. apply read_at_agree.
  intros i Range. apply Stable, Inside. cbn in Range. lia.
Qed.
