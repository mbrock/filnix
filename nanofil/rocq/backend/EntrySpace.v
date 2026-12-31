(** The loader can name more functions than the caller can reach. We
    check their address ranges against the retained heap, including the
    two words before each handle. A cache hit also needs a live global. *)
From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Values Memory.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step SelectHeap SelectFootprint
  SelectRep SelectRuntime.
From Backend Require Import HeapCheck Frozen EntryHeap CallerChain CallerRoots.
Import ListNotations.
Local Open Scope Z_scope.

Definition clear_range (ks : keys) m v p q :=
  forallb (fun b => region_test m b (fun obj =>
    apart p q (addr b-16) (Z.max (addr b) (r_end obj)) &&
    ((arr v b =? 0) || apart p q (arr v b) (arr v b + (r_end obj-addr b))))) (fst ks) &&
  forallb (fun '(_,i) => apart p q (addr i-16) (addr i)) (snd ks).
Lemma outside ks m v p q : clear_range ks m v p q = true ->
  forall x, owns (keep ks) m (arr v) x -> ~ (p <= x < q).
Proof.
  unfold clear_range. rewrite andb_true_iff,!forallb_forall. intros [Data Handle] x
    [(k & i & I & X)|(b & obj & B & O & X)].
  - pose proof (separated _ _ _ _ (Handle (k,i) I)). lia.
  - specialize (Data b B). unfold region_test in Data. rewrite O,andb_true_iff,orb_true_iff,Z.eqb_eq in Data.
    destruct Data as [D A]. apply separated in D. unfold in_array in X. destruct A as [Z0|A]; [lia|].
    apply separated in A. lia.
Qed.
Definition stack_clear ks m v := let test := clear_range ks m v in
  test (limit v-stack_slack) (stack v+8) && test (tls v) (tls v+24) && test (tls v+128) (tls v+640).
Lemma reserve ks m v : stack_clear ks m v = true ->
  forall x, owns (keep ks) m (arr v) x -> ~ reserved v x.
Proof.
  unfold stack_clear. rewrite !andb_true_iff. intros [[A B] C] x X [R|[R|R]];
    [exact (outside _ _ _ _ _ A x X R)|exact (outside _ _ _ _ _ B x X R)|exact (outside _ _ _ _ _ C x X R)].
Qed.
Definition frame_clear ks m v fs :=
  forallb (fun p => clear_range ks m v p (p+16+8*count v p)) (positions fs).
Lemma frames ks m v fs : verified v fs -> frame_clear ks m v fs = true ->
  forall x, owns (keep ks) m (arr v) x -> ~ outer_word v x.
Proof.
  intros [Prefix [Good _]] Test x X (p & o & Path & _ & Span).
  apply (chain _ _ Prefix) in Path as [P ->]. unfold frame_clear in Test.
  rewrite forallb_forall in Good,Test. specialize (Good p P). unfold good in Good.
  rewrite !andb_true_iff,Z.eqb_eq,!Z.leb_le in Good. apply (outside _ _ _ _ _ (Test p P) x X).
  destruct Span as [[R|(i & Ord & R)]|(q & (i & Index & _) & _)]; unfold count,ordinary,aux_index in *; lia.
Qed.
Definition pairs_of (gs : list global) := map (fun '(_,_,g,b,_) => Cache g b) gs.
Definition covers w gs v := forall n g flag, data_cache w n = Some (g,flag) ->
  In g (pairs_of gs) /\ (word_at v (address g) <> 0 -> word_at v (address g+8) <> 0 ->
    ro v (global_id (payload_base g)) = flag).
Definition pair_ok ks m v g := let a := address g in let b := payload_base g in
  accessible S64 a v && accessible S64 (a+8) v && clear_range ks m v a (a+16) &&
  ((word_at v a =? 0) || (word_at v (a+8) =? 0) ||
    ((word_at v a =? b) && (word_at v (a+8) =? b) && existsb (oid_eqb (global_id b)) (fst ks) &&
      region_test m (global_id b) (fun obj => match r_kind obj,r_life obj with GlobalData,Live => true | _,_ => false end))).
Lemma caches w gs ks m v : covers w gs v -> forallb (pair_ok ks m v) (pairs_of gs) = true ->
  cache_state w (keep ks) m (ro v) v /\ forall n g flag, data_cache w n = Some (g,flag) ->
  forall x, owns (keep ks) m (arr v) x -> ~ (address g <= x < address g+16).
Proof.
  rewrite forallb_forall. intros Cover Test. split; intros n g flag At;
    destruct (Cover _ _ _ At) as [I Flag]; specialize (Test _ I); unfold pair_ok in Test;
    rewrite !andb_true_iff in Test; destruct Test as [[[A B] Clear] Hit].
  - split; [exact A|]. split; [exact B|]. intros L R.
    rewrite !orb_true_iff,!andb_true_iff,!Z.eqb_eq,existsb_exists in Hit.
    destruct Hit as [[Bad|Bad]|[[[P Q] [d [D Eq]]] O]]; try contradiction.
    apply oid_eqb_eq in Eq. subst d. refine (conj P (conj Q (conj D (conj (Flag L R) _)))).
    unfold region_test in O. destruct (object_region _ _) as [r|] eqn:E; [|discriminate].
    exists r. split; [reflexivity|]. destruct (r_kind r), (r_life r); intuition discriminate.
  - exact (outside _ _ _ _ _ Clear).
Qed.
