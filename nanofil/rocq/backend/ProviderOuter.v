(** A suspended caller can keep a [[root]] above the stack space it
    lends to the callee. The runtime preserves each word that the
    collector scans there. We use the caller's original map to show
    that every byte of the word stays readable. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step
  SelectTerms SelectRep SelectStack SelectRuntime SelectRetained SelectMap SelectMapKeep SelectMapStack.
Local Open Scope Z_scope.
From Backend Require Import SelectMapOuter SelectPromotion SelectPromotionRoots.
From Backend Require ProviderFrames.

Lemma original w c v t : let s := call_machine c in
  scan_shape w s (tls s) (stack s+8) (top s) (saved_origin s) ->
  surviving s v -> outer_mapped s v -> metadata_kept w s v -> stack v <= stack s ->
  top_link s v = top s -> frame_storage w c helper v t -> outer_mapped s t.
Proof.
  intros s [_ Shape] Links Mapped Meta SP Head [Keep _] x (p & o & Link & Floor & At).
  destruct (Shape _ _ Link) as (_ & P & Q & _ & _ & _ & List & _ & _ & _ & _ & Slots).
  pose proof (ProviderFrames.visible s v Links Head p o Link) as Path.
  destruct (Keep _ _ _ Path ltac:(lia)) as [[_ A] [Origin Words]].
  destruct (Origin ltac:(right; rewrite no_hole; discriminate)) as [_ B].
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
