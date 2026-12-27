(** We connect a primary [[check]] to the metadata
    reads of an ordinary pointer load. Reaching the
    indexed move proves that the shadow array exists.
    Reaching the [[box]] read proves that the entry
    carries a tag.

    The theorem covers an unmapped read too. When the
    instruction succeeds, the machine puts the original
    metadata word in the scratch register. We forget
    that register's old origin and retain the other
    facts used by the procedure audit. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Procedure Amd64LoopGuard Amd64LoopAttempt Amd64LoopPointerLoad
  Amd64PointerReadAttemptState Amd64PointerReadAttemptEntry Amd64PointerReadAttempt
  Amd64AuditWorld Amd64AuditState Amd64AuditClaims Amd64AuditTransfer
  Amd64AuditShadowSpan Amd64AuditShadowLayout Amd64AuditShadowWord.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The address and the result

    Each metadata instruction reads a word into [%rsi].
    Its exact operand depends on the path through the
    lookup. We leave the accessibility test in the result
    so the caller can distinguish a fault from a read. *)

Definition metadata_part part := part = ArrayPart \/ part = BoxPart.

Definition metadata_attempt rt h a w storage part l v :=
  let p := read_operand part v in
  metadata_part part /\ l = read_instruction part /\
  metadata_authorized a w storage v part /\
  0 <= p /\ p + 8 <= 2^48 /\
  (forall x, p <= x < p+8 -> shadow_byte w storage x) /\
  read_at S64 (bytes v) p = read_at S64 (bytes (initial w)) p /\
  procedure_step rt h l v =
    if accessible S64 p v then
      Some (Continue None, set_reg S64 RSI (read_at S64 (bytes (initial w)) p) v)
    else None.

Lemma authorize_metadata rt h a w storage k part u v :
  well_placed a w -> shadow_layout a w storage ->
  holds_all a w k v -> shadow_intact w storage v ->
  shadow_ready k = true -> metadata_part part ->
  load_input v = load_input u -> read_path part u v ->
  read_operand part v = read_target part u ->
  metadata_attempt rt h a w storage part (read_instruction part) v.
Proof.
  intros Layout Metadata Known Stable Ready Kind Input Path Target.
  destruct (matched_span _ _ _ _ Layout Known Ready) as (root & Root & Grant).
  assert (Authorized : metadata_authorized a w storage v part).
  { destruct Kind as [->| ->].
    - exact (array_authorized _ _ _ _ _ _ Layout Metadata (proj1 Known)
               Stable Input Path Root Grant Target).
    - exact (box_authorized _ _ _ _ _ _ Layout Metadata (proj1 Known)
               Stable Input Path Root Grant Target). }
  destruct (metadata_inside _ _ _ _ _ Layout Metadata Authorized) as (Lo & Hi & Inside).
  pose proof (metadata_initial_word _ _ _ _ Inside Stable) as Word.
  split; [exact Kind|]. split; [reflexivity|]. split; [exact Authorized|].
  split; [exact Lo|]. split; [exact Hi|]. split; [exact Inside|]. split; [exact Word|].
  rewrite read_instruction_step. unfold pointer_word_step. rewrite Word.
  destruct Kind as [->| ->]; reflexivity.
Qed.

(** ## Arrivals in emitted code

    The instructions up to the box read have no labels.
    The two reads therefore need no hypothesis about
    jumps into the private labels later in the lookup. *)

Local Open Scope nat_scope.

Theorem metadata_attempt_at rt hs entry code s first cx b index part n v a w storage k :
  well_placed a w -> shadow_layout a w storage ->
  holds_all a w k v -> shadow_intact w storage v ->
  shadow_ready k = true -> metadata_part part ->
  placed_at code first (read_region cx b index) ->
  arrives rt hs entry code s n (first + read_offset part) v ->
  nth_error code (first + read_offset part) = Some (read_instruction part) /\
  metadata_attempt rt (hs n (first + read_offset part)) a w storage part
    (read_instruction part) v.
Proof.
  intros Layout Metadata Known Stable Ready Kind Here Seen.
  assert (Safe : read_entry code entry first part).
  { intros Eq. destruct Kind as [->| ->]; discriminate. }
  destruct (part_arrival _ _ _ _ _ _ _ _ _ _ _ _ Here Safe Seen)
    as (j & u & _ & _ & Input & Path & Target).
  split; [apply Here; destruct part; reflexivity|].
  exact (authorize_metadata _ _ _ _ _ _ _ _ _ Layout Metadata Known Stable Ready
           Kind Input Path Target).
Qed.

Corollary array_attempt rt hs entry code s first cx b index n v a w storage k :
  well_placed a w -> shadow_layout a w storage ->
  holds_all a w k v -> shadow_intact w storage v ->
  shadow_ready k = true -> placed_at code first (read_region cx b index) ->
  arrives rt hs entry code s n (first+6) v ->
  nth_error code (first+6) = Some (read_instruction ArrayPart) /\
  metadata_attempt rt (hs n (first+6)) a w storage ArrayPart (read_instruction ArrayPart) v.
Proof.
  intros Layout Metadata Known Stable Ready.
  exact (metadata_attempt_at rt hs entry code s first cx b index ArrayPart n v a w storage k
           Layout Metadata Known Stable Ready (or_introl eq_refl)).
Qed.

Corollary box_attempt rt hs entry code s first cx b index n v a w storage k :
  well_placed a w -> shadow_layout a w storage ->
  holds_all a w k v -> shadow_intact w storage v ->
  shadow_ready k = true -> placed_at code first (read_region cx b index) ->
  arrives rt hs entry code s n (first+10) v ->
  nth_error code (first+10) = Some (read_instruction BoxPart) /\
  metadata_attempt rt (hs n (first+10)) a w storage BoxPart (read_instruction BoxPart) v.
Proof.
  intros Layout Metadata Known Stable Ready.
  exact (metadata_attempt_at rt hs entry code s first cx b index BoxPart n v a w storage k
           Layout Metadata Known Stable Ready (or_intror eq_refl)).
Qed.

(** ## The transfer after a successful read

    The lookup writes a scratch register and leaves
    memory untouched. We do not give the new word a
    root. A later use of that word as a capability
    would require additional evidence. *)

Definition after_metadata k := Knowledge (forget (words k) [RSI]) (claims k).

Lemma scratch_sound a w k v word :
  holds_all a w k v -> holds_all a w (after_metadata k) (set_reg S64 RSI word v).
Proof.
  intros (Stable & Facts & Slots & Claims).
  split; [eapply preserves_trans; [exact Stable|apply preserves_same; reflexivity]|].
  split.
  - eapply forget_sound; [exact Facts| |apply kept_slots_same; reflexivity].
    intros r Absent. apply get_set_reg_other. intros ->. apply Absent. now left.
  - split; [now apply forget_inside|exact Claims].
Qed.

Theorem metadata_step rt h a w storage part l v k act t :
  holds_all a w k v -> shadow_intact w storage v ->
  metadata_attempt rt h a w storage part l v ->
  procedure_step rt h l v = Some (act,t) ->
  act = Continue None /\ accessible S64 (read_operand part v) v = true /\
  t = set_reg S64 RSI (read_at S64 (bytes (initial w)) (read_operand part v)) v /\
  bytes t = bytes v /\ mapped t = mapped v /\
  holds_all a w (after_metadata k) t /\ shadow_intact w storage t.
Proof.
  intros Known Stable (_ & _ & _ & _ & _ & _ & _ & Step) Run.
  rewrite Step in Run. destruct (accessible _ _ _) eqn:Mapped; [|discriminate].
  injection Run as <- <-. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [now apply scratch_sound|exact Stable].
Qed.
