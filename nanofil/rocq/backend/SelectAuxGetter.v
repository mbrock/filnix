(** A [[getter]] borrows the caller's stack frame. The first helper
    changes the map that tells the collector where to find pointers.
    We show that both maps lead to the same arrays. *)
From Stdlib Require Import ZArith Lia.
From Backend Require Import Amd64Word Amd64Machine Amd64Memory Amd64Step SelectTerms SelectRep
  SelectRuntime SelectMap SelectMapKeep SelectAuxKeep SelectMapOrigin.
Local Open Scope Z_scope.

Definition agree w v a b := a = b \/
  listed w a (word_at v a) /\ listed w b (word_at v b) /\
  forall d, d = 16 \/ d = 36 \/ d = 40 ->
    read_at S32 (bytes v) (word_at v a+d) = read_at S32 (bytes v) (word_at v b+d).

Lemma agree_loaded w v a b pl : loaded w v a pl -> loaded w v b pl -> agree w v a b.
Proof.
  intros (_ & _ & A & _ & X & Y & Z) (_ & _ & B & _ & D & E & F).
  right. split; [exact A|]. split; [exact B|]. intros d [->|[->| ->]]; congruence.
Qed.

Lemma agree_kept w v t a b : metadata_kept w v t -> agree w v a b -> agree w t a b.
Proof.
  intros Meta [Eq|(A & B & C)]; [now left|]. right.
  destruct (counts_kept _ _ _ _ Meta A) as (X & _ & S), (counts_kept _ _ _ _ Meta B) as (Y & _ & T).
  rewrite X,Y. split; [exact A|]. split; [exact B|]. intros d D. now rewrite (proj1 (S d D)),(proj1 (T d D)),C.
Qed.

Definition cell w v thread low p o i := let slot := p+16+8*i in
  listed w o (word_at v o) /\ aux_index v (word_at v o) i /\
  valid_aux v low p (word_at v o) slot /\ (forall q, aux_locations v slot q -> aux_apart thread q).

Lemma switch_cell w v thread low p o i a b : agree w v a b -> linked_frame v a p o ->
  cell w v thread low p o i -> exists r, linked_frame v b p r /\ cell w v thread low p r i.
Proof.
  intros Test Link Old. destruct (other_origin _ _ b _ _ _ Link) as [(-> & -> & NZ)|Path]; [|now exists o].
  exists b. split; [now constructor|]. destruct Test as [<-|(_ & List & C)]; [exact Old|].
  unfold cell,aux_index,valid_aux. split; [exact List|].
  rewrite <- (C 16 ltac:(auto)),<- (C 36 ltac:(auto)),<- (C 40 ltac:(auto)). exact (proj2 Old).
Qed.

Lemma move_cell w v t thread low p o i : metadata_kept w v t -> cell w v thread low p o i ->
  (forall q, aux_locations v (p+16+8*i) q -> same_word v t q) ->
  cell w t thread low p o i /\ forall q, aux_locations v (p+16+8*i) q -> aux_locations t (p+16+8*i) q.
Proof.
  intros Meta (List & I & Valid & Apart) Keep.
  destruct (counts_kept _ _ _ _ Meta List) as (Eq & _ & C).
  destruct (array_kept _ _ _ _ _ _ (proj1 (C 16 ltac:(auto))) Valid Keep) as [New Loc].
  split; [|intros; now apply Loc]. unfold cell. rewrite Eq. split; [exact List|]. split.
  - unfold aux_index. now rewrite (proj1 (C 16 ltac:(auto))),(proj1 (C 36 ltac:(auto))),(proj1 (C 40 ltac:(auto))).
  - split; [exact New|]. intros q Q. apply Apart. now apply Loc.
Qed.

Definition arrays_kept w thread v t := forall a,
  (forall p o, linked_frame v a p o -> stack v <= p /\ word_at v p <> top v) ->
  forall p o, linked_frame v a p o -> top v <= p -> stack v <= top v ->
  forall i, cell w v thread (top v+16) p o i -> agree w v a (word_at v (top v+8)) ->
  forall q, aux_locations v (p+16+8*i) q -> same_word v t q.

Lemma helper_cell w c name v t p o i : frame_storage w c name v t -> tls v = tls (call_machine c) ->
  stack v <= top v -> top v <= p -> linked_frame v (word_at v (top v+8)) p o ->
  cell w v (tls (call_machine c)) (top v+16) p o i ->
  forall q, aux_locations v (p+16+8*i) q -> same_word v t q.
Proof.
  intros [_ Keep] TLS Lo Hi Link (List & I & Valid & Away) q Q.
  rewrite <- TLS in Keep. apply (Keep _ _ Link ltac:(lia) List).
  - exists i. split; [exact I|]. split; [eapply lower_floor; [|exact Valid]; lia|exact Q].
  - rewrite TLS. now apply Away.
Qed.

Lemma helper_arrays w c name v t : frame_storage w c name v t -> tls v = tls (call_machine c) ->
  arrays_kept w (tls (call_machine c)) v t.
Proof.
  intros Keep TLS a Bounds p o Link Hi Lo i Cell Match.
  destruct (switch_cell _ _ _ _ _ _ _ _ _ Match Link Cell) as (r & Path & New).
  exact (helper_cell _ _ _ _ _ _ _ _ Keep TLS Lo Hi Path New).
Qed.

(** A push changes no array word. The same address bound protects
    the array while the caller restores its saved origin. *)
Lemma cell_floor w v thread p o i q : top v <= p -> cell w v thread (top v+16) p o i ->
  aux_locations v (p+16+8*i) q -> top v+16 <= q.
Proof.
  intros High (_ & I & Valid & _) Q. apply (storage_floor v (top v+16) p o q _ (Z.le_refl _) ltac:(lia)).
  exists i. auto.
Qed.

Definition supported w v thread a := agree w v a (word_at v (top v+8)) /\
  forall p o, linked_frame v a p o -> top v <= p /\ listed w o (word_at v o) /\
    forall i, aux_index v (word_at v o) i -> cell w v thread (top v+16) p o i.

Lemma agree_join w v a b c : agree w v a b -> agree w v c b -> agree w v a c.
Proof.
  intros A [->|[C [B Counts]]]; [exact A|]. right.
  destruct A as [->|[A [_ Same]]]; repeat split; try assumption; intros d D;
    [symmetry; now apply Counts|now rewrite Same,Counts].
Qed.

Lemma move_target w v t thread a b : supported w v thread a -> metadata_kept w v t -> top t = top v ->
  (forall p o, linked_frame v a p o -> linked_frame t a p o) ->
  (forall p o, linked_frame v a p o -> top v <= p -> forall i, cell w v thread (top v+16) p o i ->
    forall q, aux_locations v (p+16+8*i) q -> same_word v t q) ->
  aux_target w v a b -> aux_target w t a b.
Proof.
  intros [_ Slots] Meta Head Links Keep (p & o & Link & NZ & List & i & I & _ & Nonzero & j & Range & Read & NE).
  destruct (Slots _ _ Link) as (High & _ & Row). specialize (Keep _ _ Link High i (Row _ I)).
  destruct (proj1 (move_cell _ _ _ _ _ _ _ _ Meta (Row _ I) Keep)) as (New & Index & Valid & _).
  exists p,o. split; [now apply Links|]. split; [exact NZ|]. split; [exact New|]. exists i. split; [exact Index|].
  split; [eapply lower_floor; [|exact Valid]; pose proof (read_at_range S64 (bytes v) (reg64_at v RDI+16)); change (0 <= word_at v (reg64_at v RDI+16)+16); unfold word_at; lia|].
  cbn zeta. rewrite (proj1 (Keep _ (or_introl eq_refl))). split; [exact Nonzero|]. exists j.
  rewrite (proj1 (Keep _ (or_intror (conj Nonzero (or_introl eq_refl))))),
    (proj1 (Keep _ (or_intror (conj Nonzero (or_intror (ex_intro _ j (conj Range eq_refl))))))). auto.
Qed.
