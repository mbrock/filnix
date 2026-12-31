(** The private body binds one more parameter than the caller names.
    We append the [[snapshot]] to the fixed arguments. An empty call
    supplies a null pointer and retains no new object. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import SelectFootprint Plan Layout Amd64Word Amd64Machine Amd64Checks Amd64NativeHeap
  Located SelectRep SelectRuntime SelectRetained SelectHomes SelectPacket SelectGenericWords SelectFlow
  SelectVariadicStep SelectSnapshotWords SelectSnapshotKeep SelectSnapshotArgs SelectSnapshotReceive.
Import ListNotations.
Local Open Scope Z_scope.

Lemma converted_bindings m g xs b fixed : variadic_func g = true -> length fixed = length (fn_params g) ->
  bindings (private_body g) (fixed ++ [hidden m xs b]) = put va_snapshot (hidden m xs b) (bindings g fixed).
Proof.
  intros Var Enough. unfold bindings,private_body. cbn [fn_params]. unfold Abi.body_params. rewrite Var.
  assert (Join : forall (ps : list (class * name)) (ys : list Values.word), length ps = length ys ->
    combine (ps ++ [(P,va_snapshot)]) (ys ++ [hidden m xs b]) = combine ps ys ++ [((P,va_snapshot),hidden m xs b)]).
  { induction ps; intros [|x ys] Eq; try discriminate; [reflexivity|]. cbn. f_equal. apply IHps. now injection Eq. }
  rewrite Join,fold_left_app; [reflexivity|lia].
Qed.

Lemma classes R ps ys zs : delivered R ps ys zs -> Forall (fun z => wrap S64 z = z) zs ->
  Forall2 (fun p x => word_at_class (fst p) x = Some x) ps ys.
Proof.
  intro Given. induction Given; intro Fits; constructor; inversion Fits; subst; try now apply IHGiven.
  - cbn [fst word_at_class]. do 2 f_equal. apply wrap_wrap.
  - cbn [fst word_at_class]. do 2 f_equal. exact H1.
  - reflexivity.
  - apply IHGiven. now inversion H3.
Qed.

(** Writing an integer leaves the slot's initial capability alone.
    Allocation clears the slot before the adapter copies any word. *)
Lemma integer_shadow m xs b i z : fresh m (packet_request xs) b -> nth_error xs i = Some (WInt z) ->
  aux_at (promoted m xs b) (b+8*Z.of_nat i) = CNone.
Proof.
  intros Fresh At. assert (Len : (i < length xs)%nat) by (apply nth_error_Some; congruence).
  destruct (bounds m xs b Fresh i Len) as (Low & High & _).
  assert (Same : forall ys a t j, nth_error ys j = Some (WInt z) ->
    aux_at (snapshot_values ys a t) (a+8*Z.of_nat j) = aux_at t (a+8*Z.of_nat j)).
  { induction ys as [|y ys IH]; intros a t [|j] Pick; try discriminate.
    - injection Pick as ->. rewrite Z.mul_0_r,Z.add_0_r. cbn [snapshot_values].
      rewrite (proj2 (earlier ys (a+8) _ a ltac:(lia))). reflexivity.
    - rewrite Nat2Z.inj_succ. replace (a+8*Z.succ (Z.of_nat j)) with (a+8+8*Z.of_nat j) by lia.
      destruct y; cbn [snapshot_values]; rewrite (IH _ _ _ Pick); try reflexivity.
      unfold aux_at. cbn [store_aux m_aux]. now rewrite (proj2 (Z.eqb_neq (a+8+8*Z.of_nat j) a) ltac:(lia)). }
  destruct xs as [|x xs]; [cbn in Len; lia|]. unfold promoted. rewrite (Same _ _ _ _ At).
  unfold aux_at. cbn [allocated m_aux]. cbn [r_end] in High.
  assert (End : b + 8 * Z.of_nat i < b + req_extent (packet_request (x::xs))) by lia.
  now rewrite (proj2 (Z.leb_le _ _) Low),(proj2 (Z.ltb_lt _ _) End).
Qed.

Lemma packet_values w md c l v (K : tracked) ro arrays m xs b rc s u e R args raw g ys :
  let ps := fn_params g in let n := length ps in let body := private_body g in
  packed rc s u e R args xs raw ->
  ((map fst ps = firstn n (map arg_class args) /\ ys = firstn n xs) \/
   (Forall (fun p => In (fst p) [W;L;P]) ps /\ convert ps args xs = Some ys)) ->
  variadic_func g = true -> (n <= length xs)%nat -> lc_mem l = promoted m xs b ->
  (xs <> [] -> fresh m (packet_request xs) b) -> (xs = [] -> b = 0) ->
  (xs <> [] -> K (Memory.new_id m b) /\ ro (Memory.new_id m b) = true) -> retained_on w md c l v K ro arrays ->
  exists (more : tracked) arr zs, (forall d, K d -> more d) /\ (forall k i, handles K k i -> handles more k i) /\
    (forall d e, object_region d (m_regions (lc_mem l)) = Some (mkRegion d e Stack Live) -> more d -> K d) /\
    retained_on w md c l v more ro arr /\
    delivered (home_lower w more (lc_mem l) ro v) (fn_params body) (ys ++ [hidden m xs b]) (zs ++ [b;b]) /\
    Forall2 (fetch v b (lc_mem l) n) (params 0 ps) zs.
Proof.
  intros ps n body Given Classes Var Enough Mem Fresh Empty Root Held.
  destruct (keep_prefix w md c l v ro m xs b Mem Fresh n K arrays Held Root Enough)
    as (more & arr & Grow & Handles & Prior & State & Roots).
  assert (Words : forall i x, nth_error xs i = Some x -> snapshot_word x = true ->
    stored (lc_mem l) (b+8*Z.of_nat (0+i)) x).
  { intros i x At Word. rewrite Mem. destruct xs as [|y tail]; [destruct i; discriminate|].
    exact (stored_word (y::tail) i x b _ At Word). }
  assert (Prefix : exists zs, delivered (home_lower w more (lc_mem l) ro v) ps ys zs /\
    Forall2 (fetch v b (lc_mem l) n) (params 0 ps) zs).
  { destruct Classes as [[Classes ->]|[Types Conv]].
    - exact (expand _ _ _ _ _ _ _ _ v b (lc_mem l) n _ Given ps O Classes (Nat.le_refl n) Words Roots).
    - refine (expand_converted _ _ _ _ _ _ _ _ v b (lc_mem l) n _ Given (null_home w more (lc_mem l) ro v)
        ps O ys Types Conv Enough (Nat.le_refl n) Words _ Roots).
      intros i z At. rewrite Mem. apply (integer_shadow m xs b i z); [apply Fresh|exact At].
      intros ->. destruct i; discriminate. }
  destruct Prefix as (zs & Fixed & Fetch).
  exists more,arr,zs. split; [exact Grow|]. split; [exact Handles|]. split; [exact Prior|]. split; [exact State|]. split; [|exact Fetch].
  unfold body,private_body. cbn [fn_params]. unfold Abi.body_params. rewrite Var.
  destruct xs as [|x xs].
  - specialize (Empty eq_refl). subst b. apply append_pair; [exact Fixed|left; left; split; [constructor|now left]].
  - apply append_pair; [exact Fixed|]. destruct (Root ltac:(discriminate)) as [Keep Flag].
    left. left. split; [|right; exists (new_id m b); rewrite Flag; split; [reflexivity|now apply Grow]]. cbn [ptr_cap]. rewrite Mem.
    replace (Ro (Memory.new_id m b)) with (object_cap (Memory.new_id m b) (ro (Memory.new_id m b))) by now rewrite Flag.
    eapply (RegionRoot _ _ (new_id m b)). exact (found m (x::xs) b (Fresh ltac:(discriminate)) ltac:(discriminate)).
Qed.
