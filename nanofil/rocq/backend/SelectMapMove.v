(** A caller can pass more arguments than the registers can hold.
    It puts the extra words below its stack pointer. We show that
    neither those stores nor the return address change any slot the
    collector scans in the caller. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import SelectFootprint Amd64Machine Amd64Word Amd64Memory Amd64Step SelectRep SelectRuntime
  SelectMap SelectMapKeep.
Local Open Scope Z_scope.

Lemma words_above w (K K' : SelectFootprint.tracked) m m' u v h floor :
  let a := word_at u (h+8) in
  slot_words w K m u h a ->
  (forall p o, frame_chain u h a p o -> floor <= p /\ listed w o (word_at u o)) ->
  (forall x, floor <= x -> bytes v x = bytes u x) -> metadata_kept w u v ->
  (forall x obj, K x -> object_region x (m_regions m) = Some obj ->
    K' x /\ exists next, object_region x (m_regions m') = Some next) ->
  (forall k i, handles K k i -> handles K' k i) -> slot_words w K' m' v h (word_at v (h+8)).
Proof.
  intros a Words Above Same Meta More Handles.
  assert (Word : forall p, floor <= p -> word_at v p = word_at u p).
  { intros p P. apply read_at_agree. intros i I. apply Same. lia. }
  assert (Lift : forall p o, frame_chain v h (word_at v (h+8)) p o -> frame_chain u h a p o).
  { intros p o Link. induction Link as [NZ|q b Link IH Next].
    - pose proof (current u h a NZ) as Head. rewrite Word by (pose proof (proj1 (Above _ _ Head)); lia). exact Head.
    - pose proof (proj1 (Above _ _ IH)) as Q. rewrite (Word q Q) in Next |- *.
      pose proof (parent _ _ _ _ _ IH Next) as Older. rewrite Word by (pose proof (proj1 (Above _ _ Older)); lia).
      exact Older. }
  intros p o Link i I. pose proof (Lift _ _ Link) as Old. destruct (Above _ _ Old) as [Lo List].
  destruct (counts_kept _ _ _ _ Meta List) as (Eq & _ & Counts).
  unfold ordinary in I. rewrite Eq,(proj1 (Counts 16 ltac:(auto))),(proj1 (Counts 36 ltac:(auto))),
    (proj1 (Counts 40 ltac:(auto))) in I.
  rewrite Word by lia. exact (classified_more _ _ _ _ _ _ _ _ Meta More Handles (Words _ _ Old i I)).
Qed.

Theorem push_words w K m before u addr h thread :
  let v := push_address u addr in
  all_slots w K m before thread (stack before) h (word_at before (h+8)) ->
  8 <= stack u <= stack before ->
  (forall x, x < stack u \/ stack before <= x -> bytes u x = bytes before x) ->
  metadata_kept w before v -> slot_words w K m v h (word_at v (h+8)).
Proof.
  intros v [[_ Shape] Words] SP Same Meta.
  eapply words_above with (floor:=stack before); [exact Words| | |exact Meta| |auto].
  - intros p o Link. destruct (Shape _ _ Link) as (Lo & _ & _ & _ & _ & _ & List & _). auto.
  - intros x X. rewrite <- Same by (now right). unfold v,push_address. rewrite wrap_small.
    + apply write_bytes_outside. cbn. lia.
    + pose proof (get_reg_range S64 RSP u). unfold stack in *. lia.
  - intros x obj Keep At. split; [exact Keep|now exists obj].
Qed.
