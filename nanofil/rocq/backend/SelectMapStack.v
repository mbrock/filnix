(** A call adds a frame to the list that the collector scans. A return
    removes it again. We split the list at its first link so the two
    operations can use the same description of the suspended callers. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Amd64Machine Amd64Memory SelectRuntime SelectMap.
Local Open Scope Z_scope.

Definition prior_origin v h := word_at v (word_at v h + 8).

Lemma split_chain v h a p o : h <> 0 ->
  frame_chain v h a p o <-> (p = h /\ o = a) \/ frame_chain v (word_at v h) (prior_origin v h) p o.
Proof.
  intro NZ. split.
  - intro Link. induction Link as [|q b Path IH Next]; [now left|].
    right. destruct IH as [[-> _]|Tail]; [constructor; assumption|exact (parent _ _ _ _ _ Tail Next)].
  - intros [[-> ->]|Tail]; [now constructor|].
    induction Tail as [Next|q b Path IH Next]; [exact (parent _ _ _ _ _ (current _ _ _ NZ) Next)|exact (parent _ _ _ _ _ IH Next)].
Qed.

Lemma split_words w K m v h a : h <> 0 -> slot_words w K m v h a <->
  (forall i, ordinary v (word_at v a) i -> classified w K m v (word_at v (h+16+8*i))) /\
  slot_words w K m v (word_at v h) (prior_origin v h).
Proof.
  intro NZ. split.
  - intro Words. split; [exact (Words _ _ (current _ _ _ NZ))|].
    intros p o Path. apply Words with (o:=o). apply split_chain; [exact NZ|now right].
  - intros [First Rest] p o Path. apply split_chain in Path; [|exact NZ].
    destruct Path as [[-> ->]|Tail]; [exact First|exact (Rest _ _ Tail)].
Qed.

Lemma split_shape w v thread floor h a : h <> 0 -> scan_shape w v thread floor h a <->
  frame_map w v thread floor h a /\ scan_shape w v thread floor (word_at v h) (prior_origin v h).
Proof.
  intro NZ. split.
  - intros [[[|x xs] End] Map]; [contradiction|]. split; [exact (Map _ _ (current _ _ _ NZ))|].
    destruct End as (-> & _ & Tail). split; [now exists xs|].
    intros p o Path. apply Map. apply split_chain; [exact NZ|now right].
  - intros [First [[xs End] Map]]. split; [exists (h::xs); exact (conj eq_refl (conj NZ End))|].
    intros p o Path. apply split_chain in Path; [|exact NZ].
    destruct Path as [[-> ->]|Tail]; [exact First|now apply Map].
Qed.

(** The child borrows space below the caller's stack pointer. The
    collector can still read each caller frame from that lower bound. *)
Lemma lower_floor w v thread floor h a low : low <= floor ->
  scan_shape w v thread floor h a -> scan_shape w v thread low h a.
Proof.
  intros Le [End Map]. split; [exact End|]. intros p o Link.
  destruct (Map _ _ Link) as [Above Rest]. split; [lia|exact Rest].
Qed.
