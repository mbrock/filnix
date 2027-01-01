(** Mapping a stack page does not give the caller exclusive use of it.
    The collector may also need the bytes of an object, a shadow array,
    a box or a [[handle]]. We separate the storage checked at startup
    from any additional bytes that another authorized heap may use. *)
From Stdlib Require Import ZArith Bool Lia.
From Nanofil Require Import Values Memory.
From Backend Require Import Amd64Machine SelectRep SelectTerms SelectFootprint SelectRuntime
  SelectHeap HeapCheck Frozen Physical EntryHeap EntrySpace.
From Backend Require StackCompatibility PacketRoot BufferedOrigin PacketTransfer
  EntryShadow EntryFinite EntryOpaque EntryChecked.
Local Open Scope Z_scope.

(** A later heap can redirect a shadow to another header or put a
    pointer in a box. The startup inventory omits both possibilities. *)
Definition occupied (K : tracked) m ar v x := owns K m ar x \/
  (exists b obj a q, K b /\ object_region b (m_regions m) = Some obj /\
    box_at m ar v b a q /\ q <= x < q+16) \/
  exists lw cap, shadow_ref K m ar v lw cap /\ lw-16 <= x < lw.

Lemma unused K m ar v x : ~ occupied K m ar v x <->
  StackCompatibility.objects K m ar v x /\ StackCompatibility.references K m ar v x /\
  ~ handle_word K x.
Proof.
  split.
  - intro Free. split.
    + intros b obj B O.
      assert (Away : ~ (addr b-16 <= x < Z.max (addr b) (r_end obj) \/ in_array ar b obj x)).
      { intro X. apply Free. left. right. exists b,obj. auto. }
      split; [lia|]. split; [tauto|]. intros a q Box.
      assert (Outside : ~ (q <= x < q+16)).
      { intro X. apply Free. right. left. exists b,obj,a,q. auto. } lia.
    + split.
      * intros lw cap Ref X. apply Free. right. right. exists lw,cap. auto.
      * intro Held. apply Free. left. now left.
  - intros (Objects & Refs & Handles)
      [[Held|(b & obj & B & O & X)]|[(b & obj & a & q & B & O & Box & X)|(lw & cap & Ref & X)]].
    + contradiction.
    + destruct (Objects b obj B O) as (D & A & _). destruct X; [lia|contradiction].
    + pose proof (proj2 (proj2 (Objects b obj B O)) a q Box). lia.
    + exact (Refs lw cap Ref X).
Qed.

(** The loader checks unnamed function headers separately from the
    retained objects and handles. A null lower only protects bytes
    below zero, which cannot meet the stack. *)
Theorem initial ks m v rows : fresh m ->
  EntryFinite.layout v = true -> heap_ok ks m v = true -> stack_clear ks m v = true ->
  EntryOpaque.check rows ks m v = true ->
  forall x, low v <= x < stack v+8 -> ~ occupied (keep ks) m (arr v) v x.
Proof.
  intros Fresh Layout Ok Stack Test x X.
  unfold EntryFinite.layout in Layout. rewrite !andb_true_iff in Layout.
  destruct Layout as [[[[[[L _] _] _] _] _] _]. apply Z.leb_le in L.
  pose proof (heap_sound _ _ _ Ok) as H.
  assert (Clear : ~ owns (keep ks) m (arr v) x).
  { intro Held. apply (reserve _ _ _ Stack x Held). left. exact X. }
  intros [Held|[(b & obj & a & q & B & O & Box & Span)|(lw & cap & Ref & Span)]].
  - contradiction.
  - exact (no_box _ _ _ _ _ H Fresh b a q B Box).
  - destruct (EntryShadow.target _ _ _ _ H Fresh lw cap Ref)
      as [[E _]|[(b & obj & B & O & E & _)|[Eq|(k & i & _ & E & I)]]].
    + lia.
    + apply Clear. right. exists b,obj. split; [exact B|]. split; [exact O|]. left. lia.
    + subst cap. apply (EntryOpaque.away _ _ _ _ Test lw Ref x Span). left. exact X.
    + apply Clear. left. exists k,i. split; [exact I|]. lia.
Qed.

(** The runtime must keep additional storage outside the stack in
    every represented state. This includes alternative retained sets
    for the initial state, even before the first instruction runs. *)
Definition additional w ks m v :=
  forall t u, represents_memory w t u -> forall K flag ar, heap_on K u flag ar t ->
    authorized w K -> forall x, occupied K u ar t x -> ~ occupied (keep ks) m (arr v) v x ->
    ~ (low v <= x < stack v+8).

Theorem exact_space w c ks fs gs marker os functions rows :
  let v := call_machine c in let m := call_memory c in
  BufferedOrigin.buffered c = true -> fresh m -> EntryFinite.layout v = true ->
  EntryChecked.test ks m v fs gs marker os functions = true -> EntryOpaque.check rows ks m v = true ->
  (PacketRoot.stack_space w (BufferedOrigin.lender c) <-> additional w ks m v).
Proof.
  intros v m Buffer Fresh Layout Checks Test.
  unfold EntryChecked.test in Checks. rewrite !andb_true_iff in Checks.
  destruct Checks as [[[[Ok Stack] _] _] _].
  pose proof (initial _ _ _ _ Fresh Layout Ok Stack Test) as Clear.
  unfold BufferedOrigin.lender. rewrite Buffer.
  assert (End : PacketRoot.stack_end (PacketTransfer.physical c) = stack v+8).
  { unfold PacketRoot.stack_end. destruct (PacketRoot.adapter _); apply Z.add_0_r. }
  unfold PacketRoot.stack_space. rewrite End.
  split.
  - intros Space t u Rep K flag ar Heap Auth x Held _ X.
    exact (proj2 (unused _ _ _ _ _) (Space t u Rep K flag ar Heap Auth x X) Held).
  - intros New t u Rep K flag ar Heap Auth x X. apply unused. intro Held.
    exact (New t u Rep K flag ar Heap Auth x Held (Clear x X) X).
Qed.
