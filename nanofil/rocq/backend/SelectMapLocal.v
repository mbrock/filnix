(** A function can change its own slots while its callers wait. We
    separate its row from the callers' rows so that a proof about one
    store need only account for the words it writes. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Amd64Machine Amd64Word Amd64Memory Amd64Step Regs SelectRep SelectStack
  SelectRuntime SelectMap SelectMapStack SelectMapMove SelectMapKeep.
Local Open Scope Z_scope.

Definition row_words w K m v h := forall i, ordinary v (word_at v (word_at v (h+8))) i ->
  classified w K m v (word_at v (h+16+8*i)).

Definition saved_words w K m s v := slot_words w K m v (top_link s s) (word_at v (top_link s s+8)).

Lemma frame_words w K m base s u t rc :
  tls s = tls base -> frame rc s t -> bytes t = bytes u ->
  (rc_framed rc = true -> frame_link rc s <> 0) ->
  slot_words w K m u (top_link base u) (word_at u (top_link base u+8)) <->
  (rc_framed rc = true -> row_words w K m u (frame_link rc s)) /\ saved_words w K m s u.
Proof.
  intros TLS Frame Bytes Link. pose proof (frame_top _ _ _ Frame) as Head.
  replace (top_link base u) with (top_link s t) by (unfold top_link; now rewrite TLS,Bytes).
  rewrite Head. destruct (rc_framed rc) eqn:Framed.
  - rewrite split_words by (apply Link; reflexivity).
    assert (Prev : word_at u (frame_link rc s) = top_link s s).
    { unfold word_at. rewrite <- Bytes. exact (frame_parent _ _ _ Frame Framed). }
    unfold prior_origin,saved_words,row_words. rewrite Prev. tauto.
  - unfold saved_words. split; [intro H; split; [discriminate|exact H]|tauto].
Qed.

(** A register move leaves all the stack bytes alone. The new machine
    therefore has the same links, counts and ordinary slot values. *)
Lemma same_words w K m s u v : bytes v = bytes u -> mapped v = mapped u ->
  mapped_slots w s K m u -> mapped_slots w s K m v.
Proof.
  intros Bytes Map [Outer Words]. split; [unfold outer_mapped; now rewrite Map|].
  unfold top_link,word_at in *. rewrite Bytes. intros p o Link i I.
  assert (Old : frame_chain u (read_at S64 (bytes u) (tls s+16))
    (read_at S64 (bytes u) (read_at S64 (bytes u) (tls s+16)+8)) p o).
  { clear I. induction Link; [now constructor|]. unfold word_at in *. rewrite Bytes in *. now apply parent with (o:=o). }
  unfold ordinary,word_at in I. rewrite Bytes in I. specialize (Words _ _ Old i I).
  unfold word_at. rewrite Bytes. eapply classified_more with (v:=u) (K:=K) (m:=m);
    [intros x _; now rewrite Bytes,Map| |exact Words].
  intros x obj Keep At. split; [exact Keep|now exists obj].
Qed.

(** The epilogue changes the thread's top link. The caller's first
    frame and all its ordinary slots lie outside that word. *)
Definition return_map w K m base s u := outer_mapped base u /\
  all_slots w K m u (tls s) (stack s+8) (top_link s s) (word_at u (top_link s s+8)).

Lemma saved_map w K m s u v :
  all_slots w K m u (tls s) (stack s+8) (top_link s s) (word_at u (top_link s s+8)) ->
  metadata_kept w u v -> (forall p, stack s+8 <= p -> p < tls s+16 \/ tls s+24 <= p -> ~ cc s p -> bytes v p = bytes u p) ->
  saved_words w K m s v.
Proof.
  intros [[[ls End] Frames] Words] Meta Bytes. unfold saved_words. set (h := top_link s s) in *.
  assert (Same : forall x, stack s+8 <= x -> x+8 <= tls s \/ tls s+24 <= x ->
    (forall p, x <= p < x+8 -> ~ cc s p) -> word_at v x = word_at u x).
  { intros x Low Bound Away. apply read_at_agree. intros i I. cbn in I. apply Bytes; try lia. apply Away. lia. }
  destruct (same_chain u v h (word_at u (h+8)) ls End) as [_ Lift].
  { intros p o Link. destruct (Frames _ _ Link) as (Lo & _ & _ & Apart & _). pose proof (proj1 (proj1 Apart)) as Sep.
    split; [apply Same|intros; apply Same]; try lia; intros; apply (proj2 (proj1 Apart)); lia. }
  intros p o Path i I. assert (NZ : h <> 0) by (clear I; induction Path; assumption).
  destruct (Frames _ _ (current _ _ _ NZ)) as (Lo & _ & _ & Apart & _). pose proof (proj1 (proj1 Apart)) as Sep.
  rewrite Same in Path by (try lia; intros; apply (proj2 (proj1 Apart)); lia). apply Lift in Path.
  destruct (Frames _ _ Path) as (Floor & _ & _ & Safe & _ & _ & List & _).
  destruct (counts_kept _ _ _ _ Meta List) as (Eq & _ & Counts).
  unfold ordinary in I. rewrite Eq,(proj1 (Counts 16 ltac:(auto))),(proj1 (Counts 36 ltac:(auto))),
    (proj1 (Counts 40 ltac:(auto))) in I.
  destruct (proj2 Safe i I) as [Away Buffer]. pose proof (proj1 I). rewrite Same by (try lia; intros; apply Buffer; lia).
  eapply classified_more; [exact Meta| |exact (Words _ _ Path i I)].
  intros x obj Keep At. split; [exact Keep|now exists obj].
Qed.

Lemma unlink_map w K m base s u v : return_map w K m base s u ->
  top_link base v = top_link s s -> metadata_kept w u v -> mapped v = mapped u ->
  (forall p, p < tls s+16 \/ tls s+24 <= p -> bytes v p = bytes u p) -> mapped_slots w base K m v.
Proof.
  intros [Outer Slots] Top Meta Map Bytes. split; [unfold outer_mapped; now rewrite Map|].
  rewrite Top. exact (saved_map _ _ _ _ _ _ Slots Meta (fun p _ Away _ => Bytes p Away)).
Qed.
