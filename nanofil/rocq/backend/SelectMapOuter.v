(** A suspended caller can keep a [[root]] above the stack space it
    lends to the callee. The runtime preserves each word that the
    collector scans there. We use the caller's original map to show
    that every byte of the word stays readable. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step
  SelectTerms SelectRep SelectStack SelectRuntime SelectRetained SelectMap SelectMapKeep SelectMapStack.
Local Open Scope Z_scope.

Lemma mapped_word s v a : accessible S64 a s = true ->
  (forall x, a <= x < a+8 -> mapped v x = mapped s x) -> accessible S64 a v = true.
Proof.
  intros Access Same. apply all_mapped_spec. intros i I. cbn in I.
  rewrite Same by lia. exact (proj1 (all_mapped_spec _ _ _) Access i I).
Qed.

(** The top frame can change its saved origin during a helper call.
    The outer frames all lie above that frame, so the exception for
    the top origin never applies to them. *)
Theorem helper_outer w c v t ls origin :
  let s := call_machine c in let h := top_link s v in
  scan_shape w s (tls s) (stack s+8) (top s) (saved_origin s) ->
  surviving s v -> outer_mapped s v -> metadata_kept w s v ->
  stack v <= stack s -> h <> 0 -> h < stack s+8 ->
  linked_prefix v (top s) (word_at v h) ls -> row_storage w v t h origin -> outer_mapped s t.
Proof.
  intros s h [_ Shape] Links Mapped Meta SP NZ Low Prefix Keep x (p & o & Link & Floor & At).
  destruct (Shape _ _ Link) as (_ & P & Q & _ & _ & _ & List & _ & _ & _ & _ & Slots).
  pose proof (surviving_chain _ _ _ origin _ Links NZ Prefix p o Link) as Path.
  destruct (Keep _ _ Path) as [[_ A] [Origin Words]].
  assert (Ne : p <> h) by lia. destruct (Origin Ne) as [_ B].
  assert (Byte : forall a, accessible S64 a s = true -> accessible S64 a t = accessible S64 a v ->
    (forall y, a <= y < a+8 -> outer_direct s y) -> a <= x < a+8 -> mapped t x = mapped s x).
  { intros a Access Same Outer Range.
    assert (Read : accessible S64 a t = true) by (rewrite Same; apply (mapped_word s); [exact Access|intros; now apply Mapped,Outer]).
    replace x with (a+(x-a)) by lia.
    rewrite (proj1 (all_mapped_spec _ _ _) Read (x-a) ltac:(cbn; lia)).
    symmetry. apply (proj1 (all_mapped_spec _ _ _) Access). cbn. lia. }
  destruct At as [Header|(i & I & Range)].
  - destruct (Z_lt_ge_dec x (p+8)).
    + apply (Byte p P A); [|lia]. intros y Y. exists p,o. split; [exact Link|]. split; [exact Floor|left; lia].
    + apply (Byte (p+8) Q B); [|lia]. intros y Y. exists p,o. split; [exact Link|]. split; [exact Floor|left; lia].
  - destruct (counts_kept _ _ _ _ Meta List) as (Eq & _ & Counts).
    assert (Index : ordinary v (word_at v o) i).
    { unfold ordinary. now rewrite Eq,(proj1 (Counts 16 ltac:(auto))),(proj1 (Counts 36 ltac:(auto))),(proj1 (Counts 40 ltac:(auto))). }
    apply (Byte _ (Slots i I) (proj2 (Words ltac:(now rewrite Eq) i Index))); [|lia].
    intros y Y. exists p,o. split; [exact Link|]. split; [exact Floor|]. right. exists i. split; [exact I|lia].
Qed.

(** A returning import supplies a fresh scan of the caller's frames.
    The old links identify the same rows in that scan. Both scans
    require the processor to be able to read each byte of a row. *)
Lemma returned_outer w s child v h ls :
  scan_shape w s (tls s) (stack s+8) (top s) (saved_origin s) ->
  surviving s child -> linked_prefix child (top s) (top child) (h::ls) ->
  surviving child v -> top_link s v = top child -> metadata_kept w s v ->
  scan_shape w v (tls s) (stack v) (top_link s v) (word_at v (top_link s v+8)) -> outer_mapped s v.
Proof.
  intros [_ Initial] Old [Eq [NZ Tail]] Kept Head Meta [_ Scan] x (p & o & Link & _ & At).
  subst h. rewrite Head in Scan.
  assert (Lift : forall a b, linked_frame child (saved_origin child) a b ->
    frame_chain v (top child) (word_at v (top child+8)) a b).
  { intros a b Path. induction Path as [Nonzero|q r Path IH Next].
    - rewrite (proj1 (proj2 (Kept _ _ (current _ _ _ Nonzero)))). unfold saved_origin.
      rewrite (proj2 (Z.eqb_neq _ _) Nonzero). now constructor.
    - rewrite <- (proj1 (proj2 (Kept _ _ (parent _ _ _ _ _ Path Next)))).
      rewrite <- (proj1 (Kept _ _ Path)) in Next |- *. now apply parent with (o:=r). }
  destruct (Initial _ _ Link) as (_ & A & B & _ & _ & _ & List & _ & _ & _ & _ & Slots).
  destruct (Scan _ _ (Lift _ _ (surviving_chain _ _ _ (saved_origin child) _ Old NZ Tail _ _ Link)))
    as (_ & C & D & _ & _ & _ & _ & _ & _ & _ & _ & New).
  assert (Read : forall a, accessible S64 a s = true -> accessible S64 a v = true -> a <= x < a+8 -> mapped v x = mapped s x).
  { intros a S V Bounds. replace x with (a+(x-a)) by lia.
    rewrite (proj1 (all_mapped_spec _ _ _) V (x-a) ltac:(cbn; lia)).
    symmetry. apply (proj1 (all_mapped_spec _ _ _) S). cbn. lia. }
  destruct At as [Header|(i & I & Range)].
  - destruct (Z_lt_ge_dec x (p+8)); [apply (Read _ A C)|apply (Read _ B D)]; lia.
  - refine (Read _ (Slots i I) (New i _) ltac:(lia)).
    destruct (counts_kept _ _ _ _ Meta List) as (Eq & _ & Counts).
    unfold ordinary. now rewrite Eq,(proj1 (Counts 16 ltac:(auto))),(proj1 (Counts 36 ltac:(auto))),(proj1 (Counts 40 ltac:(auto))).
Qed.

(** Writing to the heap must never overwrite a pointer on the stack.
    We check each byte the collector reads against the space the caller
    lent us and the older frames it registered. *)
Definition covered_row s v p o :=
  forall x, p <= x < p+16 \/ (exists i, ordinary v (word_at v o) i /\ p+16+8*i <= x < p+24+8*i) ->
  reserved s x \/ outer_word s x.

Definition covered_shape w s v floor h a := scan_shape w v (tls s) floor h a /\
  forall p o, frame_chain v h a p o -> covered_row s v p o.

Lemma add_row w s v floor h a : h <> 0 ->
  frame_map w v (tls s) floor h a /\ covered_row s v h a ->
  covered_shape w s v floor (word_at v h) (prior_origin v h) -> covered_shape w s v floor h a.
Proof.
  intros NZ [Map Row] [Rest Tail]. split.
  - apply split_shape; auto.
  - intros p o Link. apply split_chain in Link; [|exact NZ].
    destruct Link as [[-> ->]|Older]; [exact Row|now apply Tail].
Qed.

(** The collector follows the same links on every visit to the outer
    chain. The loader's table fixes the count at each link, so we can
    recover the whole map without saving a copy at every instruction. *)
Theorem outer_shape w s v :
  scan_shape w s (tls s) (stack s+8) (top s) (saved_origin s) ->
  surviving s v -> outer_mapped s v -> metadata_kept w s v ->
  covered_shape w s v (stack s+8) (top s) (word_at v (top s+8)).
Proof.
  intros [[ls End] Shape] Links Map Meta.
  destruct (same_chain s v (top s) (saved_origin s) ls End) as [Later Lift].
  { intros p o Link. destruct (Links _ _ Link) as (A & B & _). auto. }
  split; [split; [now exists ls|]|]; intros p o Path;
    assert (Link : linked_frame s (saved_origin s) p o) by
      (apply Lift; destruct (other_origin _ _ (saved_origin s) _ _ _ Path) as [(-> & -> & NZ)|Older]; [|exact Older];
       rewrite (proj1 (proj2 (Links _ _ (current _ _ _ NZ)))); unfold saved_origin; rewrite (proj2 (Z.eqb_neq _ _) NZ); now constructor);
    destruct (Shape _ _ Link) as (Floor & P & Q & Apart & NZ & O & List & A & B & C & Size & Slots);
    destruct (counts_kept _ _ _ _ Meta List) as (Eq & Access & Counts);
    destruct (Counts 16 ltac:(auto)) as [X AX]; destruct (Counts 36 ltac:(auto)) as [Y AY];
    destruct (Counts 40 ltac:(auto)) as [Z AZ].
  2: { intros x At. right. exists p,o. split; [exact Link|]. split; [exact Floor|].
       left. unfold ordinary in At. now rewrite Eq,X,Y,Z in At. }
  unfold frame_map. cbn zeta. rewrite Eq,Access,AX,AY,AZ,X,Y,Z.
  refine (conj Floor (conj _ (conj _ (conj _ (conj NZ (conj O (conj List (conj A (conj B (conj C (conj Size _))))))))))).
  - apply (mapped_word s _ _ P). intros x R. apply Map. exists p,o. split; [exact Link|]. split; [exact Floor|left; lia].
  - apply (mapped_word s _ _ Q). intros x R. apply Map. exists p,o. split; [exact Link|]. split; [exact Floor|left; lia].
  - split; [exact (proj1 Apart)|]. intros i I. apply (proj2 Apart). unfold ordinary in I. now rewrite X,Y,Z in I.
  - intros i I. unfold ordinary in I. rewrite X,Y,Z in I. pose proof (Slots i I) as Read.
    apply (mapped_word s _ _ Read). intros x R. apply Map. exists p,o. split; [exact Link|]. split; [exact Floor|].
    right. exists i. split; [exact I|lia].
Qed.
