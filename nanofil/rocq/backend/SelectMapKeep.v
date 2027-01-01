(** A helper can install a new [[origin]] at the top of the stack.
    We follow the links it preserves to recover the older frames. The
    collector must read the same slot counts and the same ordinary
    words even if the helper maps new heap pages. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Amd64Machine Amd64Word Amd64Memory Amd64Step Amd64NativeHeap
  SelectTerms SelectFootprint SelectStack SelectRep SelectRuntime SelectMap.
Local Open Scope Z_scope.

(** A finite chain cannot visit its first link twice. Each step
    leaves fewer links to visit before the collector reaches zero. *)
Lemma same_length v h xs ys : linked_prefix v 0 h xs -> linked_prefix v 0 h ys ->
  length xs = length ys.
Proof.
  revert h ys. induction xs as [|x xs IH]; intros h [|y ys] First Second; [reflexivity| | |].
  - destruct Second as (-> & NZ & _). contradiction.
  - destruct First as (-> & NZ & _). contradiction.
  - destruct First as (-> & NZ & Tail). destruct Second as (-> & _ & Rest).
    simpl. f_equal. exact (IH _ _ Tail Rest).
Qed.

Lemma shorter v h o ls p a : linked_prefix v 0 h ls -> frame_chain v h o p a ->
  exists tail, linked_prefix v 0 (word_at v p) tail /\ (length tail < length ls)%nat.
Proof.
  intros End Link. induction Link as [NZ|q b Link IH NZ].
  - destruct ls; [contradiction|]. destruct End as (-> & _ & Tail). eexists. split; [exact Tail|simpl; lia].
  - destruct IH as ([|x xs] & End' & Size); [contradiction|].
    destruct End' as (Eq & _ & Tail). rewrite Eq. exists xs. split; [exact Tail|simpl in Size; lia].
Qed.

Lemma older v h o ls p a : linked_prefix v 0 h ls -> frame_chain v h o p a -> word_at v p <> h.
Proof.
  intros End Link Eq. destruct (shorter _ _ _ _ _ _ End Link) as (tail & Next & Size).
  rewrite Eq in Next. rewrite (same_length _ _ _ _ Next End) in Size. lia.
Qed.

(** The current origin comes from a register at a slow poll. A change
    to the saved origin in the first frame cannot affect how the
    collector reaches its parents. *)
Lemma same_chain v t h o ls : linked_prefix v 0 h ls ->
  (forall p a, frame_chain v h o p a -> word_at t p = word_at v p /\
    (p <> h -> word_at t (p+8) = word_at v (p+8))) ->
  linked_prefix t 0 h ls /\ forall p a, frame_chain t h o p a -> frame_chain v h o p a.
Proof.
  intros End Same. split.
  - assert (Go : forall xs p a, frame_chain v h o p a -> linked_prefix v 0 p xs -> linked_prefix t 0 p xs).
    { induction xs as [|x xs IH]; intros p a Link Tail; [exact Tail|].
      destruct Tail as (-> & NZ & Rest). split; [reflexivity|]. split; [exact NZ|].
      change (linked_prefix t 0 (word_at t x) xs). rewrite (proj1 (Same _ _ Link)).
      destruct (Z.eq_dec (word_at v x) 0) as [Zero|Next].
      - destruct xs; [exact Rest|]. destruct Rest as [Eq [Ne _]]. unfold word_at in Zero. congruence.
      - exact (IH _ _ (parent _ _ _ _ _ Link Next) Rest). }
    destruct ls as [|x xs]; [exact End|]. apply (Go _ _ o); [apply current; destruct End as (-> & NZ & _); assumption|exact End].
  - intros p a Path. induction Path as [NZ|q b Path IH NZ]; [now constructor|].
    rewrite (proj1 (Same _ _ IH)) in NZ |- *. pose proof (parent _ _ _ _ _ IH NZ) as Next.
    rewrite (proj2 (Same _ _ Next) (older _ _ _ _ _ _ End IH)). exact Next.
Qed.

Lemma metadata_word w v t b : metadata_kept w v t -> (forall x, b-16 <= x < b -> metadata w x) ->
  forall z x, b-16 <= x -> x + Z.of_nat (size_bytes z) <= b ->
    read_at z (bytes t) x = read_at z (bytes v) x /\ accessible z x t = accessible z x v.
Proof.
  intros Same Meta z x Low High.
  assert (M : forall i, 0 <= i < Z.of_nat (size_bytes z) -> metadata w (x+i)) by (intros; apply Meta; lia).
  split.
  - apply read_at_agree. intros i Range. exact (proj1 (Same _ (M i Range))).
  - unfold accessible. apply Bool.eq_true_iff_eq. rewrite !all_mapped_spec.
    split; intros A i R; specialize (A i R); rewrite (proj2 (Same _ (M i R))) in *; exact A.
Qed.

Lemma keep_code w v t b : metadata_kept w v t -> (forall x, b-16 <= x < b -> metadata w x) ->
  function_header v b -> function_header t b.
Proof.
  intros Same Pin Header.
  pose proof (metadata_word _ _ _ b Same Pin) as Word.
  destruct (Word S64 (b-16) ltac:(lia) ltac:(cbn; lia)) as [U A].
  destruct (Word S64 (b-8) ltac:(lia) ltac:(cbn; lia)) as [W B].
  unfold function_header. now rewrite U,A,W,B.
Qed.

Lemma keep_opaque w v t b : metadata_kept w v t ->
  outside_function w b /\ function_header v b -> outside_function w b /\ function_header t b.
Proof.
  intros Same [Pin Header]. split; [exact Pin|]. apply (keep_code _ _ _ _ Same); [|exact Header].
  intros x X. right. right. right. now exists b.
Qed.

Lemma keep_singleton w v t : metadata_kept w v t -> singleton_at v (singleton w) -> singleton_at t (singleton w).
Proof.
  intros Same [Header [Access Flags]]. set (b := singleton w) in *.
  pose proof (metadata_word _ _ _ b Same ltac:(intros; now left)) as Word.
  destruct (Word S64 (b-16) ltac:(lia) ltac:(cbn; lia)) as [U A].
  destruct (Word S64 (b-8) ltac:(lia) ltac:(cbn; lia)) as [W B].
  destruct (Word S8 (b-2) ltac:(lia) ltac:(cbn; lia)) as [F C].
  split; [|now rewrite W,B]. destruct Header. constructor; try assumption;
    unfold accessible in *; cbn [bytes mapped set_reg] in *; congruence.
Qed.

(** A helper may add an object or expose a previously unretained
    header. A word that already named an object still names one. *)
Lemma classified_more w (K K' : SelectFootprint.tracked) m m' v t b : metadata_kept w v t ->
  (forall x obj, K x -> object_region x (m_regions m) = Some obj ->
    K' x /\ exists next, object_region x (m_regions m') = Some next) ->
  (forall k i, handles K k i -> handles K' k i) ->
  classified w K m v b -> classified w K' m' t b.
Proof.
  intros Meta More Handles [Zero|[(i & obj & Eq & Live & At)|[Fn|[[-> Header]|[Outside|(k & i & Held & Eq)]]]]].
  - now left.
  - right. left. destruct (More _ _ Live At) as [Keep [r Found]]. exists i,r. auto.
  - right. right. now left.
  - right. right. right. left. split; [reflexivity|now apply (keep_singleton w v)].
  - right. right. right. right. left. eapply keep_opaque; eassumption.
  - right. right. right. right. right. exists k,i. split; auto.
Qed.

(** The loader records the number of roots and the sizes of the two
    suffixes. A helper preserves those counts along with the pointer
    from the origin to the record. *)
Lemma counts_kept w v t o : metadata_kept w v t -> listed w o (word_at v o) ->
  word_at t o = word_at v o /\ accessible S64 o t = accessible S64 o v /\
  forall d, d = 16 \/ d = 36 \/ d = 40 -> let x := word_at v o + d in
    read_at S32 (bytes t) x = read_at S32 (bytes v) x /\ accessible S32 x t = accessible S32 x v.
Proof.
  intros Meta List.
  assert (At : forall z x, (forall i, 0 <= i < Z.of_nat (size_bytes z) -> metadata w (x+i)) ->
    read_at z (bytes t) x = read_at z (bytes v) x /\ accessible z x t = accessible z x v).
  { intros z x Range. split.
    - apply read_at_agree. intros i I. exact (proj1 (Meta _ (Range i I))).
    - unfold accessible. apply Bool.eq_true_iff_eq. rewrite !all_mapped_spec.
      split; intros A i I; specialize (A i I); rewrite (proj2 (Meta _ (Range i I))) in *; exact A. }
  destruct (At S64 o) as [Origin Access].
  { intros i I. right. left. exists o,(word_at v o). split; [exact List|left; cbn in I; lia]. }
  split; [exact Origin|]. split; [exact Access|]. intros d D x. apply At. intros i I.
  right. left. exists o,(word_at v o). split; [exact List|]. right. unfold x. cbn in I. lia.
Qed.

Definition row_storage w v t h origin := forall p o, frame_chain v h origin p o ->
  same_word v t p /\ (p <> h -> same_word v t (p+8)) /\
  (listed w o (word_at v o) -> forall i, ordinary v (word_at v o) i -> same_word v t (p+16+8*i)).

(** A helper may write the top origin, but the call must still leave
    that word mapped. The other words come from the runtime's promise
    to preserve the storage of every linked frame. *)
Theorem helper_map w c v t (K K' : SelectFootprint.tracked) m m' origin :
  let thread := tls (call_machine c) in let h := top_link (call_machine c) v in
  all_slots w K m v thread (stack v) h origin ->
  metadata_kept w v t -> row_storage w v t h origin ->
  (h <> 0 -> accessible S64 (h+8) t = true) ->
  (forall x obj, K x -> object_region x (m_regions m) = Some obj ->
    K' x /\ exists next, object_region x (m_regions m') = Some next) ->
  (forall k i, handles K k i -> handles K' k i) ->
  all_slots w K' m' t thread (stack v) h origin.
Proof.
  intros thread h [[[ls End] Map] Words] Meta Keep Head More Handles.
  assert (Storage : forall p o, frame_chain v h origin p o ->
    same_word v t p /\ (p <> h -> same_word v t (p+8)) /\
    forall i, ordinary v (word_at v o) i -> same_word v t (p+16+8*i)).
  { intros p o Link. destruct (Map _ _ Link) as (Lo & _ & _ & _ & _ & _ & List & _).
    destruct (Keep _ _ Link) as [P [Q Slots]]. split; [exact P|].
    split; [exact Q|exact (Slots List)]. }
  destruct (same_chain v t h origin ls End) as [End' Lift].
  { intros p o Link. destruct (Storage p o Link) as [P [Q _]]. split; [exact (proj1 P)|].
    intros Ne. exact (proj1 (Q Ne)). }
  assert (Counts : forall p o, frame_chain v h origin p o ->
    forall i, ordinary t (word_at t o) i -> ordinary v (word_at v o) i).
  { intros p o Link i. destruct (Map _ _ Link) as (_ & _ & _ & _ & _ & _ & List & _).
    destruct (counts_kept _ _ _ _ Meta List) as (Eq & _ & C).
    unfold ordinary. now rewrite Eq,(proj1 (C 16 ltac:(auto))),(proj1 (C 36 ltac:(auto))),(proj1 (C 40 ltac:(auto))). }
  split.
  - split; [now exists ls|]. intros p o Path. pose proof (Lift _ _ Path) as Link.
    destruct (Map _ _ Link) as (Lo & P & Q & Apart & NZ & O & List & A & B & C & Size & Slots).
    destruct (Storage _ _ Link) as [[_ P'] [Q' Same]].
    destruct (counts_kept _ _ _ _ Meta List) as (Eq & O' & Cnt).
    destruct (Cnt 16 ltac:(auto)) as [X AX]. destruct (Cnt 36 ltac:(auto)) as [Y BY].
    destruct (Cnt 40 ltac:(auto)) as [Z CZ].
    unfold frame_map. cbn zeta. rewrite P',O',Eq,AX,BY,CZ,X,Y,Z.
    refine (conj Lo (conj P (conj _ (conj _ (conj NZ (conj O (conj List (conj A (conj B (conj C (conj Size _))))))))))).
    + destruct (Z.eq_dec p h) as [->|Ne]; [apply Head; destruct Link; assumption|now rewrite (proj2 (Q' Ne))].
    + split; [exact (proj1 Apart)|]. intros i I. apply (proj2 Apart). unfold ordinary in I. now rewrite X,Y,Z in I.
    + intros i I. rewrite <- Eq in I. specialize (Counts _ _ Link i I). rewrite (proj2 (Same _ Counts)). now apply Slots.
  - intros p o Path i I. pose proof (Lift _ _ Path) as Link. specialize (Counts _ _ Link i I).
    rewrite (proj1 (proj2 (proj2 (Storage _ _ Link)) i Counts)).
    exact (classified_more _ _ _ _ _ _ _ _ Meta More Handles (Words _ _ Link i Counts)).
Qed.
