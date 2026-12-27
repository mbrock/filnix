(** The procedure audit has to justify every origin it
    keeps after a machine step. Register updates leave the
    known stack words intact. A store can erase several
    origins when its byte range overlaps several words. *)

From Stdlib Require Import List ZArith Bool Lia.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine
  Amd64AuditState Amd64AuditFacts.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The words an instruction preserves

    We compare the registers outside a list of destinations
    and the bytes at each recorded slot. It suffices to
    preserve the stack interval containing those slots. *)

Definition kept_regs v t written :=
  forall r, ~ In r written -> get_reg S64 r t = get_reg S64 r v.

Definition kept_slots s v t a :=
  forall d o, In (d,o) (slots a) ->
    forall i, 0 <= i < 8 ->
      bytes t (get_reg S64 RSP s + d + i) = bytes v (get_reg S64 RSP s + d + i).

Lemma kept_slots_same s v t a :
  bytes t = bytes v -> kept_slots s v t a.
Proof. intros Same d o Member i Bound. now rewrite Same. Qed.

Lemma kept_slots_inside depth s v t a :
  slots_inside depth a ->
  (forall p, get_reg S64 RSP s - depth <= p < get_reg S64 RSP s ->
    bytes t p = bytes v p) ->
  kept_slots s v t a.
Proof. intros Inside Keep d o Member i Bound. specialize (Inside _ _ Member). apply Keep. lia. Qed.

Lemma kept_slot_sound s v t a d o :
  holds s v a -> kept_slots s v t a -> In (d,o) (slots a) ->
  read_at S64 (bytes t) (get_reg S64 RSP s + d) = word_of s o.
Proof.
  intros Valid Keep Member. rewrite <- (holds_slot _ _ _ Valid _ _ Member).
  apply read_at_agree. exact (Keep d o Member).
Qed.

Lemma holds_preserved s v t a :
  holds s v a ->
  (forall r, get_reg S64 r t = get_reg S64 r v) ->
  kept_slots s v t a -> holds s t a.
Proof.
  intros Valid Regs Keep. constructor.
  - intros r o Known. rewrite Regs. exact (holds_reg _ _ _ Valid _ _ Known).
  - intros d o Member. exact (kept_slot_sound _ _ _ _ _ _ Valid Keep Member).
Qed.

(** ## Register effects

    The write set can include registers whose new values are
    unknown. For a known result we also justify the origin
    recorded for the destination. *)

Lemma forget_reg a written r o :
  known_reg (forget a written) r = Some o <->
    ~ In r written /\ known_reg a r = Some o.
Proof.
  cbn [forget known_reg]. destruct (existsb _ _) eqn:Found.
  - apply existsb_exists in Found as (q & Member & Eq).
    apply gpr_eqb_eq in Eq. subst q. split; [discriminate|intros [Absent _]; contradiction].
  - assert (Absent : ~ In r written).
    { intro Member. assert (existsb (gpr_eqb r) written = true)
        by (apply existsb_exists; exists r; split; [exact Member|apply gpr_eqb_refl]).
      congruence. }
    split; [now split|apply proj2].
Qed.

Lemma forget_weaken a written : facts_weaken a (forget a written) = true.
Proof.
  apply facts_weaken_spec. split.
  - intros r o Known. now apply forget_reg in Known as [_ Known].
  - intros d o Member. exact Member.
Qed.

Lemma forget_inside depth a written :
  slots_inside depth a -> slots_inside depth (forget a written).
Proof. exact (fun H => H). Qed.

Theorem forget_sound s v t a written :
  holds s v a -> kept_regs v t written -> kept_slots s v t a ->
  holds s t (forget a written).
Proof.
  intros Valid Regs Keep. constructor.
  - intros r o Known. apply forget_reg in Known as [Absent At].
    rewrite (Regs r Absent). exact (holds_reg _ _ _ Valid _ _ At).
  - intros d o Member. exact (kept_slot_sound _ _ _ _ _ _ Valid Keep Member).
Qed.

Lemma remember_reg_inside depth a r value :
  slots_inside depth a -> slots_inside depth (remember_reg a r value).
Proof. exact (fun H => H). Qed.

Lemma remember_reg_after_forget s t a r value :
  holds s t (forget a [r]) ->
  (forall o, value = Some o -> get_reg S64 r t = word_of s o) ->
  holds s t (remember_reg a r value).
Proof.
  intros Rest New. constructor.
  - intros q o Known. cbn [remember_reg known_reg] in Known.
    destruct (gpr_eqb q r) eqn:Eq.
    + apply gpr_eqb_eq in Eq as ->. exact (New o Known).
    + apply (holds_reg _ _ _ Rest). cbn [forget known_reg existsb]. now rewrite Eq.
  - exact (holds_slot _ _ _ Rest).
Qed.

Theorem remember_reg_sound s v t a r value :
  holds s v a ->
  (forall q, q <> r -> get_reg S64 q t = get_reg S64 q v) ->
  kept_slots s v t a ->
  (forall o, value = Some o -> get_reg S64 r t = word_of s o) ->
  holds s t (remember_reg a r value).
Proof.
  intros Valid Others Keep New. apply remember_reg_after_forget; [|exact New].
  eapply forget_sound; [exact Valid| |exact Keep].
  intros q Absent. apply Others. intros ->. apply Absent. now left.
Qed.

Lemma remember_set_reg s v a r value bits :
  holds s v a ->
  (forall o, value = Some o -> wrap S64 bits = word_of s o) ->
  holds s (set_reg S64 r bits v) (remember_reg a r value).
Proof.
  intros Valid Origin. eapply remember_reg_sound; [exact Valid| | |].
  - intros q Other. now apply get_set_reg_other.
  - apply kept_slots_same. reflexivity.
  - intros o Known. rewrite get_set_reg_same by reflexivity. now apply Origin.
Qed.

(** ## Overlapping writes

    A new origin describes a complete eight-byte store.
    Earlier facts survive precisely when all their bytes
    lie outside the written interval. *)

Lemma store_slot_spec a d width value q o :
  In (q,o) (slots (store_slot a d width value)) <->
    (q = d /\ width = 8 /\ value = Some o) \/
    (In (q,o) (slots a) /\ (q + 8 <= d \/ d + width <= q)).
Proof.
  assert (Kept : In (q,o) (filter (separate_word d width) (slots a)) <->
      In (q,o) (slots a) /\ (q + 8 <= d \/ d + width <= q)).
  { rewrite filter_In. unfold separate_word; cbn [fst]. now rewrite orb_true_iff, !Z.leb_le. }
  destruct value as [new|]; cbn [slots store_slot].
  - destruct (width =? 8) eqn:Wide.
    + apply Z.eqb_eq in Wide. subst width. cbn [In]. rewrite Kept. intuition congruence.
    + apply Z.eqb_neq in Wide. rewrite Kept. intuition congruence.
  - rewrite Kept. intuition congruence.
Qed.

Lemma store_slot_inside_if depth a d width value :
  slots_inside depth a ->
  (forall o, width = 8 -> value = Some o -> -depth <= d /\ d + 8 <= 0) ->
  slots_inside depth (store_slot a d width value).
Proof.
  intros Inside Fits q o Member. apply store_slot_spec in Member as [[-> [Wide Known]]|[Old _]].
  - exact (Fits o Wide Known).
  - exact (Inside _ _ Old).
Qed.

Lemma store_slot_inside depth a d width value :
  slots_inside depth a -> -depth <= d -> d + width <= 0 ->
  slots_inside depth (store_slot a d width value).
Proof.
  intros Inside Lo Hi. apply store_slot_inside_if; [exact Inside|]. intros o Wide Known. lia.
Qed.

Definition writes_within v t p width :=
  forall x, x < p \/ p + width <= x -> bytes t x = bytes v x.

Definition stored_origin s t d width value :=
  forall o, width = 8 -> value = Some o ->
    read_at S64 (bytes t) (get_reg S64 RSP s + d) = word_of s o.

Lemma kept_slots_apart s v t a depth p width :
  slots_inside depth a ->
  writes_within v t p width ->
  p + width <= get_reg S64 RSP s - depth \/ get_reg S64 RSP s <= p ->
  kept_slots s v t a.
Proof.
  intros Inside Write Apart. eapply kept_slots_inside; [exact Inside|].
  intros x Range. apply Write. lia.
Qed.

Lemma store_slot_words s v t a d width value :
  holds s v a ->
  writes_within v t (get_reg S64 RSP s + d) width ->
  stored_origin s t d width value ->
  forall q o, In (q,o) (slots (store_slot a d width value)) ->
    read_at S64 (bytes t) (get_reg S64 RSP s + q) = word_of s o.
Proof.
  intros Valid Write Source q o Member.
  apply store_slot_spec in Member as [[-> [Wide Known]]|[Old Apart]].
  - exact (Source o Wide Known).
  - rewrite <- (holds_slot _ _ _ Valid _ _ Old). apply read_at_agree.
    intros i Bound. change (0 <= i < 8) in Bound. apply Write. lia.
Qed.

Theorem store_slot_sound s v t a d width value :
  holds s v a ->
  (forall r, get_reg S64 r t = get_reg S64 r v) ->
  writes_within v t (get_reg S64 RSP s + d) width ->
  stored_origin s t d width value ->
  holds s t (store_slot a d width value).
Proof.
  intros Valid Regs Write Source. constructor.
  - intros r o Known. rewrite Regs. exact (holds_reg _ _ _ Valid _ _ Known).
  - exact (store_slot_words _ _ _ _ _ _ _ Valid Write Source).
Qed.

(** ## Combined effects

    A push writes a stack word and changes the stack pointer.
    An exchange can write a word and change another register.
    The memory proof is the same in both cases. *)

Theorem store_forget_sound s v t a written d width value :
  holds s v a -> kept_regs v t written ->
  writes_within v t (get_reg S64 RSP s + d) width ->
  stored_origin s t d width value ->
  holds s t (forget (store_slot a d width value) written).
Proof.
  intros Valid Regs Write Source. constructor.
  - intros r o Known. apply forget_reg in Known as [Absent At].
    rewrite (Regs r Absent). exact (holds_reg _ _ _ Valid _ _ At).
  - exact (store_slot_words _ _ _ _ _ _ _ Valid Write Source).
Qed.

Theorem store_remember_sound s v t a r src d width value :
  holds s v a ->
  (forall q, q <> r -> get_reg S64 q t = get_reg S64 q v) ->
  (forall o, src = Some o -> get_reg S64 r t = word_of s o) ->
  writes_within v t (get_reg S64 RSP s + d) width ->
  stored_origin s t d width value ->
  holds s t (remember_reg (store_slot a d width value) r src).
Proof.
  intros Valid Others New Write Source. apply remember_reg_after_forget; [|exact New].
  eapply store_forget_sound; [exact Valid| |exact Write|exact Source].
  intros q Absent. apply Others. intros ->. apply Absent. now left.
Qed.

Lemma store_slot_write s v a d z bits value :
  holds s v a ->
  (forall o, z = S64 -> value = Some o -> wrap S64 bits = word_of s o) ->
  holds s (set_bytes (write_at z (bytes v) (get_reg S64 RSP s + d) bits) v)
    (store_slot a d (Z.of_nat (size_bytes z)) value).
Proof.
  intros Valid Source. eapply store_slot_sound; [exact Valid|intros; reflexivity| |].
  - intros x Outside. now apply write_bytes_outside.
  - intros o Wide Known. destruct z; try discriminate Wide.
    rewrite bytes_set_bytes, read_write_at_same. exact (Source _ eq_refl Known).
Qed.
