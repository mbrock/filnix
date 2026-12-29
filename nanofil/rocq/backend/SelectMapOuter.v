(** A suspended caller can keep a [[root]] above the stack space it
    lends to the callee. The runtime preserves each word that the
    collector scans there. We use the caller's original map to show
    that every byte of the word stays readable. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step
  SelectTerms SelectRep SelectStack SelectRuntime SelectRetained SelectMap SelectMapKeep.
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
Theorem helper_outer w c name v t ls :
  let s := call_machine c in let h := top_link s v in
  scan_shape w s (tls s) (stack s+8) (top s) (saved_origin s) ->
  surviving s v -> outer_mapped s v -> metadata_kept w s v ->
  stack v <= stack s -> h <> 0 -> h < stack s+8 ->
  linked_prefix v (top s) (word_at v h) ls -> frame_storage w c name v t -> outer_mapped s t.
Proof.
  intros s h [_ Shape] Links Mapped Meta SP NZ Low Prefix Keep x (p & o & Link & Floor & At).
  destruct (Shape _ _ Link) as (_ & P & Q & _ & _ & _ & List & _ & _ & _ & _ & Slots).
  pose proof (surviving_chain _ _ _ 0 _ Links NZ Prefix p o Link) as Path.
  destruct (Keep _ _ _ Path ltac:(lia)) as [[_ A] [Origin Words]].
  assert (Ne : p <> h) by lia. destruct (Origin (or_introl Ne)) as [_ B].
  assert (Byte : forall a, accessible S64 a s = true -> accessible S64 a t = accessible S64 a v ->
    (forall y, a <= y < a+8 -> outer_word s y) -> a <= x < a+8 -> mapped t x = mapped s x).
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
    apply (Byte _ (proj2 (Slots i I)) (proj2 (Words ltac:(now rewrite Eq) i Index))); [|lia].
    intros y Y. exists p,o. split; [exact Link|]. split; [exact Floor|]. right. exists i. split; [exact I|lia].
Qed.

(** The collector follows the same links on every visit to the outer
    chain. The loader's table fixes the count at each link, so we can
    recover the whole map without saving a copy at every instruction. *)
Theorem outer_shape w s v :
  scan_shape w s (tls s) (stack s+8) (top s) (saved_origin s) ->
  surviving s v -> outer_mapped s v -> metadata_kept w s v ->
  scan_shape w v (tls s) (stack s+8) (top s) (word_at v (top s+8)).
Proof.
  intros [[ls End] Shape] Links Map Meta.
  destruct (same_chain s v (top s) (saved_origin s) ls End) as [Later Lift].
  { intros p o Link. destruct (Links _ _ Link). auto. }
  split; [now exists ls|]. intros p o Path.
  assert (Link : linked_frame s (saved_origin s) p o).
  { apply Lift. destruct (other_origin _ _ (saved_origin s) _ _ _ Path) as [(-> & -> & NZ)|Older]; [|exact Older].
    rewrite (proj2 (Links _ _ (current _ _ _ NZ))). unfold saved_origin. rewrite (proj2 (Z.eqb_neq _ _) NZ). now constructor. }
  destruct (Shape _ _ Link) as (Floor & P & Q & Apart & NZ & O & List & A & B & C & Size & Slots).
  destruct (counts_kept _ _ _ _ Meta List) as (Eq & Access & Counts).
  destruct (Counts 16 ltac:(auto)) as [X AX]. destruct (Counts 36 ltac:(auto)) as [Y AY].
  destruct (Counts 40 ltac:(auto)) as [Z AZ].
  unfold frame_map. cbn zeta. rewrite Eq,Access,AX,AY,AZ,X,Y,Z.
  refine (conj Floor (conj _ (conj _ (conj Apart (conj NZ (conj O (conj List (conj A (conj B (conj C (conj Size _))))))))))).
  - apply (mapped_word s _ _ P). intros x R. apply Map. exists p,o. split; [exact Link|]. split; [exact Floor|left; lia].
  - apply (mapped_word s _ _ Q). intros x R. apply Map. exists p,o. split; [exact Link|]. split; [exact Floor|left; lia].
  - intros i I. unfold ordinary in I. rewrite X,Y,Z in I. destruct (Slots i I) as [Away Read]. split; [exact Away|].
    apply (mapped_word s _ _ Read). intros x R. apply Map. exists p,o. split; [exact Link|]. split; [exact Floor|].
    right. exists i. split; [exact I|lia].
Qed.
