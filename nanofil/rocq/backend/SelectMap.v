(** The collector scans every ordinary slot of a linked frame, even if
    the function will never read that slot again. We separate the
    addresses the collector can read from the values it finds there.
    The two suffixes for jump buffers and local arrays lie outside
    the ordinary range. *)

From Stdlib Require Import List ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Amd64Machine Amd64Word Amd64Memory Amd64Flow Amd64NativeHeap Amd64Step Amd64Checks
  Located SelectTerms SelectFootprint SelectStack SelectRep SelectRuntime.
Local Open Scope Z_scope.

Definition thread_reserve : Z := 24.

(** The caller can change ordinary roots while a callee runs. For
    these words we track readability alone. The auxiliary arrays
    retain both their addresses and their contents. *)
Definition outer_direct s x := exists p o, linked_frame s (saved_origin s) p o /\ stack s + 8 <= p /\
  (p <= x < p+16 \/ exists i, ordinary s (word_at s o) i /\ p+16+8*i <= x < p+24+8*i).
Definition outer_mapped s v := forall x, outer_direct s x -> mapped v x = mapped s x.

Definition classified w (K : SelectFootprint.tracked) m v b :=
  b = 0 \/ (exists i obj, addr i = b /\ K i /\ object_region i (m_regions m) = Some obj) \/
  (exists n, function_lower w n = Some b) \/ (b = singleton w /\ singleton_at v b) \/
  (outside_function w b /\ function_header v b) \/ exists k i, SelectFootprint.handles K k i /\ addr i = b.

Definition slot_words w K m v head origin := forall p o, frame_chain v head origin p o ->
  forall i, ordinary v (word_at v o) i -> classified w K m v (word_at v (p+16+8*i)).

(** The runtime follows inline origins before it reads a function's
    counts. We model only direct function origins here. A zero count
    of local arrays cannot by itself identify a direct origin. *)
Definition frame_map w v thread floor p o :=
  floor <= p /\ accessible S64 p v = true /\ accessible S64 (p+8) v = true /\
  frame_apart_at thread v p (word_at v o) /\ o <> 0 /\ accessible S64 o v = true /\
  let info := word_at v o in let count off := read_at S32 (bytes v) (info+off) in
  listed w o info /\ accessible S32 (info+16) v = true /\
  accessible S32 (info+36) v = true /\ accessible S32 (info+40) v = true /\
  count 36 + count 40 <= count 16 /\
  forall i, ordinary v info i -> accessible S64 (p+16+8*i) v = true.

Definition scan_shape w v thread floor head origin :=
  (exists ls, linked_prefix v 0 head ls) /\
  forall p o, frame_chain v head origin p o -> frame_map w v thread floor p o.

Definition all_slots w K m v thread floor head origin :=
  scan_shape w v thread floor head origin /\ slot_words w K m v head origin.

(** A store must miss every byte the collector can read. The original
    caller supplies its own arrays. A function that installs another
    array must put it inside the stack space it borrowed. *)
Definition covered_aux s v h origin := forall p o, frame_chain v h origin p o ->
  forall i, aux_index v (word_at v o) i -> forall q, aux_locations v (p+16+8*i) q ->
  forall x, q <= x < q+8 -> reserved s x \/ outer_word s x.

Definition mapped_aux w s K m v h origin :=
  aux_rows w K m v (tls s) (stack s+8) h origin /\ covered_aux s v h origin.

Definition mapped_slots w s K m v := let h := top_link s v in let a := word_at v (h+8) in
  outer_mapped s v /\ slot_words w K m v h a /\ mapped_aux w s K m v h a.

(** At entry, the caller supplies a map of the frames above the return
    address. It also shows that the collector can reach every object
    the caller asks the callee to keep. *)
Lemma import_map w K s m : caller_roots w K s m <->
  all_slots w K m s (tls s) (stack s+8) (top s) (saved_origin s) /\
  rooted w K s (saved_origin s) m /\ aux_rows w K m s (tls s) (stack s+8) (top s) (saved_origin s).
Proof.
  split.
  - intros (End & Frames & Roots & Arrays & Values). split; [|now split]. split.
    + split; [exact End|]. intros p o Link.
      destruct (Frames _ _ Link) as (P & Q & NZ & O & List & Floor & Apart & A & B & C & D & Words).
      refine (conj Floor (conj P (conj Q (conj Apart (conj NZ (conj O (conj List (conj A (conj B (conj C (conj D _))))))))))).
      exact Words.
    + intros p o Link i I.
      destruct (Frames _ _ Link) as (_ & _ & NZ & _ & List & _ & _ & _ & _ & _ & _ & Words).
      destruct (Z.eq_dec (word_at s (p+16+8*i)) 0) as [Zero|Nonzero]; [now left|].
      right. apply Values; [|exact Nonzero]. exists p,o. split; [exact Link|].
      split; [exact NZ|]. split; [exact List|]. exists i. split; [exact I|]. split; [exact (Words i I)|reflexivity].
  - intros [[[End Map] Values] [Roots Arrays]]. split; [exact End|]. split.
    + intros p o Link. destruct (Map p o Link) as (Floor & P & Q & Apart & NZ & O & List & A & B & C & D & Words).
      refine (conj P (conj Q (conj NZ (conj O (conj List (conj Floor (conj _ (conj A (conj B (conj C (conj D _))))))))))).
      * exact Apart.
      * exact Words.
    + split; [exact Roots|]. split; [exact Arrays|]. intros b (p & o & Link & _ & _ & i & I & _ & Eq) Nonzero.
      specialize (Values _ _ Link i I). rewrite Eq in Values. now destruct Values.
Qed.

Lemma initial_map w K s m : caller_roots w K s m ->
  all_slots w K m s (tls s) (stack s+8) (top_link s s) (word_at s (top_link s s+8)).
Proof.
  intro H. destruct (proj1 (import_map _ _ _ _) H) as [[[End Frames] Words] _].
  change (all_slots w K m s (tls s) (stack s+8) (top s) (word_at s (top s+8))).
  assert (Same : forall p o, frame_chain s (top s) (word_at s (top s+8)) p o -> linked_frame s (saved_origin s) p o).
  { intros p o Link. assert (NZ : top s <> 0) by (induction Link; assumption).
    unfold linked_frame,saved_origin.
    destruct (top s =? 0) eqn:E; [apply Z.eqb_eq in E; contradiction|exact Link]. }
  split; [split; [exact End|]|]; intros p o Link; [apply Frames|apply Words]; now apply Same.
Qed.

Lemma initial_slots w K s m : caller_roots w K s m -> mapped_slots w s K m s.
Proof.
  intro Roots. split; [intros x _; reflexivity|]. split; [exact (proj2 (initial_map _ _ _ _ Roots))|].
  destruct (proj1 (import_map _ _ _ _) Roots) as [[[_ Frames] _] [_ Arrays]].
  change (mapped_aux w s K m s (top s) (word_at s (top s+8))).
  assert (Same : forall p o, frame_chain s (top s) (word_at s (top s+8)) p o -> linked_frame s (saved_origin s) p o).
  { intros p o Link. assert (NZ : top s <> 0) by (induction Link; assumption).
    unfold linked_frame,saved_origin. now rewrite (proj2 (Z.eqb_neq _ _) NZ). }
  split; intros p o Link; apply Same in Link; [exact (Arrays _ _ Link)|].
  intros i I q Loc x X. right. exists p,o. split; [exact Link|]. split; [exact (proj1 (Frames _ _ Link))|].
  right. exists q. split; [|exact X]. exists i. split; [exact I|].
  exact (conj (proj1 (proj2 (Arrays _ _ Link) i I)) Loc).
Qed.

(** The collector sees the stored word. If a [[lower]] points at the
    free singleton, the original object need no longer be in the heap. *)
Lemma classify_home w K m ro v b cap : home_lower w K m ro v b cap -> classified w K m v b.
Proof.
  intros [[[Root Keep]|(x & obj & _ & _ & _ & _ & _ & Pin & Header)]|[(n & _ & Pin & _)|[(d & _ & -> & Pin & Header)|(k & i & _ & -> & Held)]]].
  - destruct Root as [|d r Found]; [now left|]. right. left. exists d,r. split; [reflexivity|]. split; [|exact Found].
    destruct Keep as [Bad|(i & Eq & Live)]; [destruct (ro d); discriminate|]. unfold object_cap in Eq. destruct (ro d), (ro i); congruence.
  - right. right. right. left. now split.
  - right. right. left. now exists n.
  - right. right. right. right. left. now split.
  - right. right. right. right. right. now exists k,i.
Qed.

(** At a slow [[poll]], the collector starts with the [[origin]] in RSI.
    It reads every older origin from the frame that owns it. *)
Lemma other_origin v head old new p o : frame_chain v head new p o ->
  (p = head /\ o = new /\ head <> 0) \/ frame_chain v head old p o.
Proof.
  intro Link. induction Link as [NZ|q a Below IH NZ]; [now left|].
  right. destruct IH as [[-> [_ Nonzero]]|Older].
  - exact (parent _ _ _ _ _ (current _ _ _ Nonzero) NZ).
  - exact (parent _ _ _ _ _ Older NZ).
Qed.

Lemma reorigin w K m v thread floor head old new :
  let a := word_at v old in let b := word_at v new in
  all_slots w K m v thread floor head old ->
  new <> 0 -> accessible S64 new v = true -> listed w new b ->
  (forall d, d = 16 \/ d = 36 \/ d = 40 -> accessible S32 (b+d) v = true /\
    read_at S32 (bytes v) (b+d) = read_at S32 (bytes v) (a+d)) ->
  all_slots w K m v thread floor head new.
Proof.
  intros a b [[End Map] Words] NZ O List Counts.
  destruct (Counts 16 ltac:(auto)) as [A E]. destruct (Counts 36 ltac:(auto)) as [B F].
  destruct (Counts 40 ltac:(auto)) as [C G].
  assert (Index : forall i, ordinary v b i -> ordinary v a i) by (unfold ordinary; now rewrite E,F,G).
  split.
  - split; [exact End|]. intros p o Link.
    destruct (other_origin _ _ old _ _ _ Link) as [(-> & -> & Nonzero)|Earlier]; [|now apply Map].
    destruct (Map _ _ (current _ _ _ Nonzero)) as (Lo & P & Q & Away & _ & _ & _ & _ & _ & _ & Size & Slots).
    refine (conj Lo (conj P (conj Q (conj _ (conj NZ (conj O (conj List (conj A (conj B (conj C (conj _ _))))))))))).
    + split; [exact (proj1 Away)|]. intros i I. exact (proj2 Away i (Index i I)).
    + fold b. now rewrite E,F,G.
    + intros i I. exact (Slots i (Index i I)).
  - intros p o Link i I. destruct (other_origin _ _ old _ _ _ Link) as [(-> & -> & Nonzero)|Earlier].
    + exact (Words _ _ (current _ _ _ Nonzero) i (Index i I)).
    + exact (Words _ _ Earlier i I).
Qed.

(** A slot can be dead in the IR and still keep an object alive.
    The collector sees the word itself, so the object remains in the
    smaller set even if no live temporary names it. *)
Lemma scan_small w K m v thread floor origin :
  all_slots w K m v thread floor (top v) origin ->
  all_slots w (scanned w K v origin m) m v thread floor (top v) origin.
Proof.
  intros [Shape Words]. split; [exact Shape|]. intros p o Link i I.
  destruct (proj2 Shape p o Link) as (_ & _ & _ & _ & NZ & _ & List & _ & _ & _ & _ & Slots).
  assert (Path : traced_slot w v origin (word_at v (p+16+8*i))).
  { exists p,o. split; [exact Link|]. split; [exact NZ|]. split; [exact List|].
    exists i. split; [exact I|]. split; [exact (Slots i I)|reflexivity]. }
  destruct (Words p o Link i I) as [Zero|[(id & obj & Eq & Keep & Obj)|[Fn|[Free|[Outside|(k & id & Held & Eq)]]]]].
  - now left.
  - right. left. exists id,obj. split; [exact Eq|]. split; [split; [exact Keep|]|exact Obj]. apply SelectRuntime.direct. now rewrite Eq.
  - right. right. now left.
  - right. right. right. now left.
  - right. right. right. right. now left.
  - right. right. right. right. right. exists k,id. split; [split; [exact Held|left; now rewrite Eq]|exact Eq].
Qed.
