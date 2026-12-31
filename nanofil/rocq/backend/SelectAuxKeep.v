(** A helper may change the heap and the current [[origin]]. It must
    leave each local array in place. We first recover the array address
    and count, then use the count to recover every element. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Values Memory.
From Backend Require Import SelectFootprint Amd64Machine Amd64Word Amd64Memory Amd64Step Amd64NativeHeap
  SelectTerms SelectRep SelectRuntime SelectMap SelectMapKeep.
Local Open Scope Z_scope.

Lemma lower_floor v floor floor' p info slot : floor' <= floor ->
  valid_aux v floor p info slot -> valid_aux v floor' p info slot.
Proof.
  intros Le [Read [Zero|[Order Array]]].
  - split; [exact Read|now left].
  - split; [exact Read|]. right. split; [lia|exact Array].
Qed.

Lemma storage_readable v floor p o q : aux_storage v floor p o q -> aux_readable v q.
Proof.
  intros (i & I & [Read Array] & Loc). destruct Loc as [->|[NZ Loc]]; [exact Read|].
  destruct Array as [Zero|[_ [Count [_ Items]]]]; [contradiction|].
  destruct Loc as [->|(j & J & ->)]; [exact Count|now apply Items].
Qed.

Lemma readable_kept v t q : same_word v t q -> aux_readable v q -> aux_readable t q.
Proof. intros [_ Map]. unfold aux_readable. now rewrite Map. Qed.

Lemma array_kept v t floor p info slot :
  read_at S32 (bytes t) (info+16) = read_at S32 (bytes v) (info+16) ->
  valid_aux v floor p info slot -> (forall q, aux_locations v slot q -> same_word v t q) ->
  valid_aux t floor p info slot /\ (forall q, aux_locations t slot q <-> aux_locations v slot q).
Proof.
  intros Count [Read Array] Keep. pose proof (Keep slot (or_introl eq_refl)) as Head.
  unfold aux_locations,valid_aux. cbn zeta. rewrite (proj1 Head),Count. cbn zeta in Array.
  destruct Array as [Zero|[Order [Size [Bound Items]]]].
  - split; [split; [exact (readable_kept _ _ _ Head Read)|now left]|tauto].
  - destruct (Z.eq_dec (word_at v slot) 0) as [Zero|NZ].
    { split; [split; [exact (readable_kept _ _ _ Head Read)|now left]|tauto]. }
    pose proof (Keep _ (or_intror (conj NZ (or_introl eq_refl)))) as Len.
    rewrite (proj1 Len). split; [|intros; reflexivity]. split; [exact (readable_kept _ _ _ Head Read)|].
    right. split; [exact Order|]. split; [exact (readable_kept _ _ _ Len Size)|]. split; [exact Bound|].
    intros i Range. eapply readable_kept; [apply Keep|exact (Items _ Range)]. right. split; [exact NZ|]. right. now exists i.
Qed.

(** A heap store and a helper preserve the same array words for
    different reasons. The store misses the protected bytes, while
    a helper must honor the origin recorded in the frame. *)
Theorem keep_rows w s v t (K K' : SelectFootprint.tracked) m m' floor h origin :
  scan_shape w v (tls s) floor h origin -> mapped_aux w s K m v h origin -> metadata_kept w v t ->
  row_storage w v t h origin ->
  (forall p o, frame_chain v h origin p o -> floor <= p -> listed w o (word_at v o) ->
    forall q, aux_storage v (stack s+8) p o q -> aux_apart (tls s) q -> same_word v t q) ->
  (forall x obj, K x -> object_region x (m_regions m) = Some obj ->
    K' x /\ exists next, object_region x (m_regions m') = Some next) ->
  (forall k i, handles K k i -> handles K' k i) -> mapped_aux w s K' m' t h origin.
Proof.
  intros [[ls End] Map] [Rows Cover] Meta Links Arrays More Handles.
  destruct (same_chain v t h origin ls End) as [_ Lift].
  { intros a b Link. destruct (Links _ _ Link) as [P [Q _]]. split; [exact (proj1 P)|].
    intros Ne. exact (proj1 (Q Ne)). }
  split; intros p o Path; pose proof (Lift _ _ Path) as Link;
    destruct (Map _ _ Link) as (Lo & _ & _ & _ & _ & _ & List & _);
    destruct (counts_kept _ _ _ _ Meta List) as (Eq & _ & C);
    destruct (Rows _ _ Link) as [Sentinel Slots]; unfold aux_index; cbn zeta;
    rewrite Eq,(proj1 (C 16 ltac:(auto))),(proj1 (C 36 ltac:(auto))),(proj1 (C 40 ltac:(auto))).
  1: split; [exact Sentinel|].
  all: intros i I; destruct (Slots i I) as (Valid & Away & Items);
    set (slot := p+16+8*i) in *;
    assert (Keep : forall q, aux_locations v slot q -> same_word v t q) by
      (intros q InArray; apply (Arrays p o Link Lo List q); [exists i; exact (conj I (conj Valid InArray))|exact (Away _ InArray)]);
    destruct (array_kept _ _ _ _ _ _ (proj1 (C 16 ltac:(auto))) Valid Keep) as [New Old].
  2: { intros q H. exact (Cover _ _ Link i I q (proj1 (Old q) H)). }
  split; [exact New|]. split; [intros q H; exact (Away q (proj1 (Old q) H))|].
  rewrite (proj1 (Keep slot (or_introl eq_refl))). intro NZ.
  rewrite (proj1 (Keep _ (or_intror (conj NZ (or_introl eq_refl))))). intros j Range.
  rewrite (proj1 (Keep _ (or_intror (conj NZ (or_intror (ex_intro _ j (conj Range eq_refl))))))).
  exact (classified_more _ _ _ _ _ _ _ _ Meta More Handles (Items NZ j Range)).
Qed.
