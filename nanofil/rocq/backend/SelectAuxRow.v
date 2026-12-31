(** A private instruction can change the youngest [[frame]]. We
    separate its arrays from those of its callers, whose words all
    lie above the return address. *)
From Stdlib Require Import ZArith Lia.
From Nanofil Require Import Values Memory.
From Backend Require Import Regs Amd64Word Amd64Machine Amd64Memory Amd64Step
  SelectTerms SelectRep SelectStack SelectRuntime SelectMap SelectMapKeep SelectMapStack SelectAuxKeep.
Local Open Scope Z_scope.

Definition array_slot w s K m u p info slot :=
  valid_aux u (stack s+8) p info slot /\
  (forall q, aux_locations u slot q -> aux_apart (tls s) q /\
    forall x, q <= x < q+8 -> reserved s x \/ outer_word s x) /\
  let a := word_at u slot in a <> 0 -> forall j, 0 <= j < word_at u a ->
    classified w K m u (word_at u (a+8+8*j)).

Definition array_row w s K m u p o := let info := word_at u o in
  (read_at S32 (bytes u) (info+40) <> 0 -> read_at S32 (bytes u) (info+16) < 2^32-1) /\
  forall i, aux_index u info i -> array_slot w s K m u p info (p+16+8*i).

Lemma mapped_rows w s K m u h a : mapped_aux w s K m u h a <->
  forall p o, frame_chain u h a p o -> array_row w s K m u p o.
Proof.
  split.
  - intros [Rows Cover] p o Link. destruct (Rows _ _ Link) as [Bound Cells].
    split; [exact Bound|]. intros i I. destruct (Cells i I) as [Good [Apart Items]].
    split; [exact Good|]. split; [intros q Q; exact (conj (Apart q Q) (Cover _ _ Link i I q Q))|exact Items].
  - intro Rows. split; intros p o Link; destruct (Rows _ _ Link) as [Bound Cells].
    + split; [exact Bound|]. intros i I. destruct (Cells i I) as [Good [Apart Items]].
      split; [exact Good|]. split; [intros q Q; exact (proj1 (Apart q Q))|exact Items].
    + intros i I q Q. exact (proj2 (proj1 (proj2 (Cells i I)) q Q)).
Qed.

Lemma frame_arrays w K m base s u t rc :
  tls s = tls base -> frame rc s t -> bytes t = bytes u ->
  (rc_framed rc = true -> frame_link rc s <> 0) ->
  mapped_aux w base K m u (top_link base u) (word_at u (top_link base u+8)) <->
  (rc_framed rc = true -> array_row w base K m u (frame_link rc s) (word_at u (frame_link rc s+8))) /\
  mapped_aux w base K m u (top_link s s) (word_at u (top_link s s+8)).
Proof.
  intros TLS Frame Bytes Link. rewrite !mapped_rows.
  replace (top_link base u) with (top_link s t) by (unfold top_link; now rewrite TLS,Bytes).
  rewrite (frame_top _ _ _ Frame). destruct (rc_framed rc) eqn:F.
  2: { split; [intro Rows; split; [discriminate|exact Rows]|tauto]. }
  assert (Prev : word_at u (frame_link rc s) = top_link s s).
  { unfold word_at. rewrite <- Bytes. exact (frame_parent _ _ _ Frame F). }
  specialize (Link eq_refl). split.
  - intro Rows. split; [intro; apply Rows; now constructor|].
    intros p o Path. apply Rows,split_chain; [exact Link|right; unfold prior_origin; now rewrite Prev].
  - intros [Head Tail] p o Path. apply split_chain in Path; [|exact Link].
    destruct Path as [[-> ->]|Path]; [now apply Head|]. unfold prior_origin in Path. rewrite Prev in Path. now apply Tail.
Qed.

Lemma same_array w s K m u v p info slot :
  metadata_kept w u v -> read_at S32 (bytes v) (info+16) = read_at S32 (bytes u) (info+16) ->
  array_slot w s K m u p info slot ->
  (forall q, aux_locations u slot q -> same_word u v q) -> array_slot w s K m v p info slot.
Proof.
  intros Meta Count [Valid [Away Items]] Keep.
  destruct (array_kept _ _ _ _ _ _ Count Valid Keep) as [New Loc].
  split; [exact New|]. split; [intros q Q; apply Away; now apply Loc|].
  cbn zeta. rewrite (proj1 (Keep slot (or_introl eq_refl))). intro NZ.
  rewrite (proj1 (Keep _ (or_intror (conj NZ (or_introl eq_refl))))). intros j Range.
  rewrite (proj1 (Keep _ (or_intror (conj NZ (or_intror (ex_intro _ j (conj Range eq_refl))))))).
  eapply classified_more; [exact Meta| |intros k0 i0 h0; exact h0|exact (Items NZ j Range)].
  intros x obj Live At. split; [exact Live|now exists obj].
Qed.

Lemma update_row w s K m u v p o : metadata_kept w u v -> listed w o (word_at u o) ->
  array_row w s K m u p o ->
  (forall i, aux_index u (word_at u o) i -> array_slot w s K m u p (word_at u o) (p+16+8*i) ->
    array_slot w s K m v p (word_at u o) (p+16+8*i)) -> array_row w s K m v p o.
Proof.
  intros Meta List [Bound Slots] Step. destruct (counts_kept _ _ _ _ Meta List) as (Eq & _ & C).
  unfold array_row,aux_index. rewrite Eq,(proj1 (C 16 ltac:(auto))),(proj1 (C 36 ltac:(auto))),(proj1 (C 40 ltac:(auto))).
  split; [exact Bound|]. intros i I. exact (Step i I (Slots i I)).
Qed.

Lemma arrays_above w s K m u v h floor : let a := word_at u (h+8) in
  floor <= stack s+8 -> mapped_aux w s K m u h a ->
  (forall p o, frame_chain u h a p o -> floor <= p /\ listed w o (word_at u o)) ->
  (forall x, floor <= x -> bytes v x = bytes u x) -> mapped v = mapped u -> metadata_kept w u v ->
  mapped_aux w s K m v h (word_at v (h+8)).
Proof.
  intros a High Rows Above Same Map Meta. rewrite mapped_rows in Rows |- *.
  assert (Word : forall p, floor <= p -> word_at v p = word_at u p).
  { intros p P. apply read_at_agree. intros i I. apply Same. lia. }
  intros p o Link. assert (Old : frame_chain u h a p o).
  { induction Link as [NZ|q b Link IH Next].
    - pose proof (current u h a NZ) as Head. rewrite Word by (pose proof (proj1 (Above _ _ Head)); lia). exact Head.
    - pose proof (proj1 (Above _ _ IH)) as Q. rewrite (Word q Q) in Next |- *.
      pose proof (parent _ _ _ _ _ IH Next) as Older. rewrite Word by (pose proof (proj1 (Above _ _ Older)); lia). exact Older. }
  destruct (Above _ _ Old) as [Low List]. eapply update_row; [exact Meta|exact List|exact (Rows _ _ Old)|].
  intros i I Slot. eapply same_array; [exact Meta|exact (proj1 (proj2 (proj2 (counts_kept _ _ _ _ Meta List)) 16 ltac:(auto)))|exact Slot|].
  intros q Q. split; [apply Word|unfold accessible; now rewrite Map].
  apply (storage_floor u (stack s+8) p o q floor High ltac:(lia)). exists i. exact (conj I (conj (proj1 Slot) Q)).
Qed.
