(** A pointer load can read two kinds of metadata outside
    the primary object. The [[aux]] array holds one shadow
    word at each pointer offset. An odd shadow word names
    a [[box]] whose second word contains the lower bound.

    We state what the caller must supply about these
    allocations at entry. The array can be absent, and a
    permitted word can be unmapped. That lets us reason
    about the address of an attempted read even if it
    faults. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64Aux Amd64AuditWorld Amd64AuditRun
  Amd64AuditBytes Amd64AuditShadowSpan.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The initial metadata

    The header designates an array or contains zero.
    The extent of that array follows the object size.
    We require the entire array and every allocated box
    to lie outside the caller's ordinary memory areas. *)

Record shadow_storage := ShadowStorage {
  array_base : Z -> Z;
  allocated_box : Z -> Prop
}.

Definition shadow_extent b obj := Z.max 0 (r_end obj - b).

Definition metadata_zone a w p n :=
  0 <= p /\ 0 <= n /\ p + n <= 2 ^ 48 /\
  (p + n <= sp w - stack_depth a \/ sp w + 8 <= p) /\
  (p + n <= thread w \/ thread w + 24 <= p) /\
  forall b obj, object_region b (m_regions (objects w)) = Some obj ->
    p + n <= addr b - 16 \/ Z.max (addr b) (r_end obj) <= p.

Definition shadow_slot storage b p := array_base storage b + (p-b).

Definition initial_entry w storage b p :=
  read_at S64 (bytes (initial w)) (shadow_slot storage b p).

Record shadow_layout a w storage : Prop := {
  initial_array : forall b obj, object_region b (m_regions (objects w)) = Some obj ->
    aux_address (bytes (initial w)) (addr b) = array_base storage (addr b);
  array_zone : forall b obj, object_region b (m_regions (objects w)) = Some obj ->
    array_base storage (addr b) <> 0 ->
    metadata_zone a w (array_base storage (addr b)) (shadow_extent (addr b) obj);
  tagged_slot : forall b obj p,
    object_region b (m_regions (objects w)) = Some obj ->
    array_base storage (addr b) <> 0 -> addr b <= p -> p + 8 <= r_end obj -> p mod 8 = 0 ->
    let word := initial_entry w storage (addr b) p in
    word mod 2 <> 0 -> allocated_box storage (word-1);
  box_zone : forall box, allocated_box storage box -> metadata_zone a w box 16
}.

Definition shadow_byte w storage x :=
  (exists b obj,
     object_region b (m_regions (objects w)) = Some obj /\
     array_base storage (addr b) <> 0 /\
     array_base storage (addr b) <= x < array_base storage (addr b) + shadow_extent (addr b) obj) \/
  (exists box, allocated_box storage box /\ box <= x < box+16).

Lemma shadow_separate a w storage x :
  well_placed a w -> shadow_layout a w storage -> shadow_byte w storage x -> caller_byte a w x.
Proof.
  intros Fit Layout Byte.
  assert (Zone : exists p n, metadata_zone a w p n /\ p <= x < p+n).
  { destruct Byte as [(b & obj & Found & Present & InArray)|(box & Known & InBox)].
    - exists (array_base storage (addr b)),(shadow_extent (addr b) obj).
      exact (conj (array_zone _ _ _ Layout _ _ Found Present) InArray).
    - exists box,16. exact (conj (box_zone _ _ _ Layout _ Known) InBox). }
  destruct Zone as (p & n & (_ & _ & _ & Stack & Thread & Objects) & Inside).
  split; [lia|]. split; [lia|].
  intros root obj Root _ Found. pose proof (root_address _ _ _ Fit Root). specialize (Objects _ _ Found). lia.
Qed.

(** ## Protecting the shadow bytes

    An ordinary audited instruction can only write the
    stack, the thread link or a permitted payload. The
    poll helper must also preserve the metadata that we
    use to interpret subsequent pointer loads. *)

Definition shadow_poll w storage rt :=
  forall x, shadow_byte w storage x -> outside_poll w rt x.

Definition shadow_unchanged w storage v t :=
  forall x, shadow_byte w storage x -> bytes t x = bytes v x.

Definition shadow_intact w storage t := shadow_unchanged w storage (initial w) t.

Lemma shadow_ordinary_step rt h a w storage l v act t :
  well_placed a w -> shadow_layout a w storage -> shadow_poll w storage rt ->
  safe_attempt rt h a w l v ->
  procedure_step rt h l v = Some (act,t) ->
  shadow_unchanged w storage v t.
Proof.
  intros Layout Metadata Poll Safe Step x Byte.
  exact (step_preserves_byte _ _ _ _ _ _ _ _ _ Safe
    (caller_byte_outside _ _ _ Layout (shadow_separate _ _ _ _ Layout Metadata Byte))
    (Poll x Byte) Step).
Qed.

Lemma shadow_unchanged_trans w storage u v t :
  shadow_unchanged w storage u v -> shadow_unchanged w storage v t ->
  shadow_unchanged w storage u t.
Proof.
  intros First Second x Byte. now rewrite (Second _ Byte), (First _ Byte).
Qed.

Lemma shadow_unchanged_read w storage v t :
  bytes t = bytes v -> shadow_unchanged w storage v t.
Proof. intros Same x _. now rewrite Same. Qed.

(** ## The slot inside the array

    The origin of the primary word fixes the offset in
    the array. We can bound the entire shadow word and
    recover its initial contents at any later state that
    has preserved these bytes. *)

Lemma slot_bounds a w storage b obj p :
  shadow_layout a w storage ->
  object_region b (m_regions (objects w)) = Some obj ->
  array_base storage (addr b) <> 0 -> addr b <= p -> p+8 <= r_end obj ->
  0 <= shadow_slot storage (addr b) p /\ shadow_slot storage (addr b) p + 8 <= 2 ^ 48.
Proof.
  intros Layout Found Present Begin End.
  destruct (array_zone _ _ _ Layout _ _ Found Present) as (Lo & _ & Hi & _).
  unfold shadow_extent in Hi. unfold shadow_slot. lia.
Qed.

Lemma slot_preserved w storage t b obj p :
  shadow_intact w storage t ->
  object_region b (m_regions (objects w)) = Some obj ->
  array_base storage (addr b) <> 0 -> addr b <= p -> p+8 <= r_end obj ->
  read_at S64 (bytes t) (shadow_slot storage (addr b) p) = initial_entry w storage (addr b) p.
Proof.
  intros Intact Found Present Begin End. apply read_at_agree.
  intros i Inside. apply Intact. left. exists b,obj.
  split; [exact Found|]. split; [exact Present|].
  unfold shadow_slot, shadow_extent. cbn in Inside. lia.
Qed.

Lemma box_preserved w storage t box :
  shadow_intact w storage t -> allocated_box storage box ->
  read_at S64 (bytes t) (box+8) = read_at S64 (bytes (initial w)) (box+8).
Proof.
  intros Intact Known. apply read_at_agree. intros i Inside. apply Intact.
  right. exists box. split; [exact Known|]. cbn in Inside. lia.
Qed.
