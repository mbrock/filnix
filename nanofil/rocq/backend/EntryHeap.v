(** A frozen object cannot carry a redirected lower or a box. A private
    write must preserve its header, payload and array, as well as the
    headers of handles and opaque functions that its shadows name. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Values Memory.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Checks
  Amd64NativeHeap Amd64Aux Amd64Published SelectHeap SelectFootprint SelectRep SelectRuntime.
From Backend Require Import HeapCheck Frozen.
Local Open Scope Z_scope.

Definition fresh m := (forall b obj, object_region b (m_regions m) = Some obj -> r_life obj = Live) /\
  (forall a n, aux_at m a <> Fn n) /\ forall a, atomic_address m a = None.
Lemma frozen data hs s : fresh (memory data hs s).
Proof.
  split.
  - intros b obj. change (object_region b (map region_of data) = Some obj -> r_life obj = Live).
    induction data as [|[[[[p u] t] bs] ws] rest IH]; [discriminate|].
    cbn [map object_region]. destruct (oid_eqb _ _); [intros E; injection E as <-; reflexivity|exact IH].
  - split; [|reflexivity]. intros a n. unfold aux_at,memory. cbn [m_aux].
    destruct (a mod 8 =? 0); [|discriminate]. destruct (M.find _ _) as [b|]; [|discriminate].
    unfold classify. destruct (b =? 0); [discriminate|].
    destruct (find _ data) as [[[[[p u] t] bs] ws]|].
    + unfold object_cap. destruct (Z.testbit t 49); discriminate.
    + destruct (find (fun '(p,_,_,_) => p =? b) hs) as [[[[p u] t] ws]|]; discriminate.
Qed.

Definition owns (K : tracked) m arrays x := handle_word K x \/ exists b obj, K b /\
  object_region b (m_regions m) = Some obj /\
  (addr b-16 <= x < Z.max (addr b) (r_end obj) \/ in_array arrays b obj x).
Section Heap.
Variable K : tracked.
Variable m : mem.
Variable flag : oid -> bool.
Variable arrays : oid -> Z.
Variable v : machine.
Hypothesis H : heap_on K m flag arrays v.
Hypothesis F : fresh m.

Lemma direct_slot b obj a : K b -> object_region b (m_regions m) = Some obj ->
  pointer_position (addr b) obj a -> arrays b <> 0 ->
  let tag := read_at S64 (bytes v) (arrays b + (a-addr b)) in
  tag mod 2 = 0 /\ forall t,
    (aux_at m a = OpaqueFn tag -> function_header t tag) -> lower_on K m flag t tag (aux_at m a).
Proof.
  intros B O P NZ tag. pose proof (shadows_on _ _ _ _ _ H b obj B O a P) as S.
  unfold shadow_on in S. rewrite (proj2 (Z.eqb_neq _ _) NZ) in S.
  destruct S as (_ & _ & _ & Pair & _ & Root). unfold pair_entry in Pair.
  fold tag in Pair,Root. destruct (tag mod 2 =? 0) eqn:E.
  - unfold resolved in Root. rewrite E in Root. split; [now apply Z.eqb_eq|]. intros t Header.
    destruct Root as [[Good|(i & r & R & Dead & _)]|[(n & Bad & _)|[(d & C & L & _)|Handle]]].
    + left. now left.
    + rewrite (proj1 F _ _ R) in Dead. discriminate.
    + contradiction (proj1 (proj2 F) _ _ Bad).
    + subst d. right. right. left. exists tag. auto.
    + right. right. now right.
  - rewrite (proj2 (proj2 F) a) in Pair. destruct Pair as (_ & _ & _ & _ & _ & Bad). discriminate.
Qed.

Lemma no_box b a q : K b -> ~ box_at m arrays v b a q.
Proof.
  intros B (obj & O & P & NZ & Al & E). pose proof (proj1 (direct_slot _ _ _ B O P NZ)) as Even.
  rewrite E in Even. apply Z.mod_divide in Al,Even; try lia. destruct Al,Even. lia.
Qed.

Lemma intact t : private_change v v t -> (forall x, owns K m arrays x -> ~ reserved v x) ->
  forall x, owns K m arrays x -> bytes t x = bytes v x.
Proof. intros Change Clear x X. apply Change. specialize (Clear x X). unfold reserved in Clear. unfold cc,cc_at in *. lia. Qed.

Theorem durable : (forall x, owns K m arrays x -> ~ reserved v x) ->
  (forall b, shadow_ref K m arrays v b (OpaqueFn b) ->
    forall t, mapped t = mapped v -> private_change v v t -> function_header t b) ->
  private_heap v K m flag arrays v.
Proof.
  intros Clear Headers t Map Change. pose proof (intact t Change Clear) as Same.
  assert (Data : forall b obj, K b -> object_region b (m_regions m) = Some obj ->
    forall x, addr b-16 <= x < Z.max (addr b) (r_end obj) \/ in_array arrays b obj x -> bytes t x = bytes v x).
  { intros b obj B O x X. apply Same. right. now exists b,obj. }
  assert (Box : forall b a q, K b -> ~ box_at m arrays t b a q).
  { intros b a q B Q. apply (no_box b a q B). eapply same_box; [reflexivity| |exact Q].
    intros r R x A. apply (Data _ _ B R). now right. }
  constructor.
  - intros b r B R. eapply header_unchanged; [exact Map| |exact (headers_on _ _ _ _ _ H _ _ B R)].
    intros x X. apply (Data _ _ B R). left. lia.
  - exact (disjoint_on _ _ _ _ _ H).
  - intros b r B R x X. rewrite (Data _ _ B R x) by (left; lia). exact (payload_on _ _ _ _ _ H _ _ B R x X).
  - rewrite Map. exact (mapped_on _ _ _ _ _ H).
  - intros b r B R. destruct (array_on _ _ _ _ _ H _ _ B R) as [M A].
    split; [unfold accessible; now rewrite Map|]. rewrite <- A. unfold aux_address. f_equal.
    apply read_at_agree. intros i I. cbn in I. apply (Data _ _ B R). left. lia.
  - exact (space_on _ _ _ _ _ H).
  - intros b r B R a P. pose proof (shadows_on _ _ _ _ _ H _ _ B R _ P) as Old.
    unfold shadow_on in *. destruct (arrays b =? 0) eqn:E; [exact Old|]. apply Z.eqb_neq in E.
    destruct (direct_slot _ _ _ B R P E) as [Even Root]. cbn zeta in Old |- *.
    rewrite (same_tag arrays v t b r a P E (fun x A => Data _ _ B R x (or_intror A))).
    unfold resolved,pair_entry. rewrite Even,Z.eqb_refl. destruct Old as (L & U & M & _).
    refine (conj L (conj U (conj _ (conj (proj2 (proj2 F) a) (conj Even (Root t _)))))).
    + unfold accessible. now rewrite Map.
    + intro Cap. apply Headers; [|exact Map|exact Change]. exists b,r,a.
      unfold resolved. rewrite Even,Z.eqb_refl. auto 8.
  - exact (ends_aligned _ _ _ _ _ H).
  - intros b a q B Q. contradiction (Box _ _ _ B Q).
  - intros k i I. pose proof (special_headers _ _ _ _ _ H k i I) as Header.
    assert (Read : forall d, d = 8 \/ d = 16 -> read_at S64 (bytes t) (addr i-d) = read_at S64 (bytes v) (addr i-d)).
    { intros d D. apply read_at_agree. intros j J. cbn in J. apply Same. left. exists k,i. split; [exact I|lia]. }
    unfold handle_header,header_target,accessible. rewrite Map,!Read by auto. exact Header.
  - exact (special_unique _ _ _ _ _ H).
  - intros x X b r B R. destruct (special_space _ _ _ _ _ H x X b r B R) as [A [N _]].
    split; [exact A|]. split; [exact N|]. intros a q Q. contradiction (Box _ _ _ B Q).
Qed.
End Heap.
