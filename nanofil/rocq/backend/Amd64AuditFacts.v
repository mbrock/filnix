(** The procedure audit represents a known word by an
    input register and a displacement. We justify the
    initial facts, their interpretation in a machine state,
    and the comparison of facts at a control-flow join. *)

From Stdlib Require Import List ZArith Bool Lia.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64AuditState.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Inputs and displacements

    The initial machine supplies all the register values.
    Adding a displacement to a known word has the same
    effect as adding it to that word's origin. *)

Lemma origin_eqb_eq a b : origin_eqb a b = true <-> a = b.
Proof.
  destruct a as [r d], b as [r' d']. cbn [origin_eqb].
  rewrite andb_true_iff, gpr_eqb_eq, Z.eqb_eq.
  split; [intros [-> ->]|intro Eq; injection Eq as -> ->]; auto.
Qed.

Lemma has_origin_eq o opt : has_origin o opt = true <-> opt = Some o.
Proof.
  destruct opt as [other|]; [|split; discriminate].
  cbn [has_origin]. rewrite origin_eqb_eq. split; congruence.
Qed.

Lemma word_of_range s o : 0 <= word_of s o < size_modulus S64.
Proof. destruct o. apply wrap_range. Qed.

Lemma initial_holds s : holds s s initial_facts.
Proof.
  constructor.
  - intros r o Known. injection Known as <-. cbn [word_of].
    rewrite Z.add_0_r. symmetry. apply wrap_small, get_reg_range.
  - intros d o [].
Qed.

Lemma initial_inside depth : slots_inside depth initial_facts.
Proof. intros d o []. Qed.

Lemma word_of_offset s src delta o :
  offset_origin src delta = Some o ->
  exists old, src = Some old /\ wrap S64 (word_of s old + delta) = word_of s o.
Proof.
  destruct src as [[r d]|]; [|discriminate].
  intro Known. injection Known as <-. exists (Origin r d). split; [reflexivity|].
  cbn [word_of]. now rewrite wrap_add_l, Z.add_assoc.
Qed.

Lemma offset_origin_sound s v a r delta o :
  holds s v a ->
  offset_origin (known_reg a r) delta = Some o ->
  wrap S64 (get_reg S64 r v + delta) = word_of s o.
Proof.
  intros Valid Known. destruct (word_of_offset s _ _ _ Known) as (old & Source & Eq).
  now rewrite (holds_reg _ _ _ Valid _ _ Source).
Qed.

Lemma known_slot_in a d o :
  known_slot a d = Some o -> In (d,o) (slots a).
Proof.
  unfold known_slot. destruct (find _ _) as [[k value]|] eqn:Found; [|discriminate].
  intros Eq. injection Eq as <-. apply find_some in Found as [Member Offset].
  cbn [fst] in Offset. now apply Z.eqb_eq in Offset as <-.
Qed.

Lemma known_slot_sound s v a d o :
  holds s v a -> known_slot a d = Some o ->
  read_at S64 (bytes v) (get_reg S64 RSP s + d) = word_of s o.
Proof.
  intros Valid Found. apply (holds_slot _ _ _ Valid). now apply known_slot_in.
Qed.

Lemma known_slot_inside depth a d o :
  slots_inside depth a -> known_slot a d = Some o -> -depth <= d /\ d + 8 <= 0.
Proof. intros Inside Found. exact (Inside d o (known_slot_in _ _ _ Found)). Qed.

(** ## Forgetting information

    A control-flow edge can supply more facts than its
    destination needs. Every required register must have
    the same origin, and every required slot must occur
    in the incoming list. *)

Definition supplies strong weak :=
  (forall r o, known_reg weak r = Some o -> known_reg strong r = Some o) /\
  (forall d o, In (d,o) (slots weak) -> In (d,o) (slots strong)).

Lemma all_regs_complete r : In r all_regs.
Proof. destruct r; unfold all_regs; repeat (first [left; reflexivity|right]). Qed.

Lemma contains_slot_spec a d o :
  contains_slot a (d,o) = true <-> In (d,o) (slots a).
Proof.
  unfold contains_slot. rewrite existsb_exists. split.
  - intros ([offset origin] & Member & Both). cbn [fst snd] in Both.
    rewrite andb_true_iff, Z.eqb_eq, origin_eqb_eq in Both.
    now destruct Both as [-> ->].
  - intros Member. exists (d,o). split; [exact Member|].
    rewrite andb_true_iff, Z.eqb_eq, origin_eqb_eq. now split.
Qed.

Theorem facts_weaken_spec strong weak :
  facts_weaken strong weak = true <-> supplies strong weak.
Proof.
  unfold facts_weaken. rewrite andb_true_iff, !forallb_forall. split.
  - intros [Regs Slots]. split.
    + intros r o Known. specialize (Regs r (all_regs_complete r)).
      rewrite Known in Regs. now apply has_origin_eq.
    + intros d o Member. apply contains_slot_spec. now apply Slots.
  - intros [Regs Slots]. split.
    + intros r _. destruct (known_reg weak r) as [o|] eqn:Known; [|reflexivity].
      apply has_origin_eq. exact (Regs _ _ Known).
    + intros [d o] Member. now apply contains_slot_spec, Slots.
Qed.

Theorem facts_weaken_sound s v strong weak :
  facts_weaken strong weak = true -> holds s v strong -> holds s v weak.
Proof.
  rewrite facts_weaken_spec. intros [Regs Slots] Valid. constructor.
  - intros r o Known. apply (holds_reg _ _ _ Valid). now apply Regs.
  - intros d o Member. apply (holds_slot _ _ _ Valid). now apply Slots.
Qed.

Lemma facts_weaken_inside depth strong weak :
  facts_weaken strong weak = true ->
  slots_inside depth strong -> slots_inside depth weak.
Proof.
  rewrite facts_weaken_spec. intros [_ Slots] Inside d o Member.
  exact (Inside _ _ (Slots _ _ Member)).
Qed.

Lemma facts_weaken_refl a : facts_weaken a a = true.
Proof. apply facts_weaken_spec. split; auto. Qed.

Lemma facts_weaken_trans a b c :
  facts_weaken a b = true -> facts_weaken b c = true -> facts_weaken a c = true.
Proof.
  rewrite !facts_weaken_spec. intros [ABreg ABslot] [BCreg BCslot].
  split; intros; auto.
Qed.

(** ## A common destination

    The meet keeps exactly the register and slot facts that
    the incoming states share. Either predecessor can establish
    this result, and every other common destination accepts it. *)

Lemma facts_meet_reg a b r o :
  known_reg (facts_meet a b) r = Some o <->
    known_reg a r = Some o /\ known_reg b r = Some o.
Proof.
  cbn [known_reg facts_meet]. destruct (known_reg a r) as [src|]; [|intuition discriminate].
  destruct (has_origin src (known_reg b r)) eqn:Test.
  - apply has_origin_eq in Test. split; [intro Eq; now rewrite Test|apply proj1].
  - split; [discriminate|]. intros [Eq Known]. injection Eq as <-.
    apply has_origin_eq in Known. congruence.
Qed.

Lemma facts_meet_slot a b d o :
  In (d,o) (slots (facts_meet a b)) <->
    In (d,o) (slots a) /\ In (d,o) (slots b).
Proof. cbn [facts_meet slots]. rewrite filter_In, contains_slot_spec. reflexivity. Qed.

Lemma facts_meet_left a b : facts_weaken a (facts_meet a b) = true.
Proof.
  apply facts_weaken_spec. split.
  - intros r o Known. exact (proj1 (proj1 (facts_meet_reg _ _ _ _) Known)).
  - intros d o Member. exact (proj1 (proj1 (facts_meet_slot _ _ _ _) Member)).
Qed.

Lemma facts_meet_right a b : facts_weaken b (facts_meet a b) = true.
Proof.
  apply facts_weaken_spec. split.
  - intros r o Known. exact (proj2 (proj1 (facts_meet_reg _ _ _ _) Known)).
  - intros d o Member. exact (proj2 (proj1 (facts_meet_slot _ _ _ _) Member)).
Qed.

Theorem facts_meet_spec a b weak :
  facts_weaken (facts_meet a b) weak = true <->
  facts_weaken a weak = true /\ facts_weaken b weak = true.
Proof.
  split.
  - intro Common. split.
    + exact (facts_weaken_trans _ _ _ (facts_meet_left a b) Common).
    + exact (facts_weaken_trans _ _ _ (facts_meet_right a b) Common).
  - rewrite !facts_weaken_spec. intros [[Areg Aslot] [Breg Bslot]]. split.
    + intros r o Known. apply facts_meet_reg. split; auto.
    + intros d o Member. apply facts_meet_slot. split; auto.
Qed.

Theorem facts_meet_sound s v a b :
  holds s v a \/ holds s v b -> holds s v (facts_meet a b).
Proof.
  intros [Left|Right].
  - exact (facts_weaken_sound _ _ _ _ (facts_meet_left a b) Left).
  - exact (facts_weaken_sound _ _ _ _ (facts_meet_right a b) Right).
Qed.

Lemma facts_meet_inside depth a b :
  slots_inside depth a \/ slots_inside depth b -> slots_inside depth (facts_meet a b).
Proof.
  intros [Left|Right].
  - exact (facts_weaken_inside _ _ _ (facts_meet_left a b) Left).
  - exact (facts_weaken_inside _ _ _ (facts_meet_right a b) Right).
Qed.
