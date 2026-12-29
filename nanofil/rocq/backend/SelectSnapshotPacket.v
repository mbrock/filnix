(** The private body binds one more parameter than the caller names.
    We append the [[snapshot]] to the fixed arguments. An empty call
    supplies a null pointer and retains no new object. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Amd64Word Amd64Machine Amd64Checks Amd64NativeHeap
  Located SelectRep SelectRuntime SelectRetained SelectHomes SelectPacket SelectGenericWords
  SelectVariadicStep SelectSnapshotWords SelectSnapshotKeep SelectSnapshotArgs SelectSnapshotReceive.
Import ListNotations.
Local Open Scope Z_scope.

Definition actuals m g xs b := firstn (length (fn_params g)) xs ++ [hidden m xs b].

Lemma body_bindings m g xs b : variadic_func g = true -> (length (fn_params g) <= length xs)%nat ->
  bindings (private_body g) (actuals m g xs b) =
    put va_snapshot (hidden m xs b) (bindings g (firstn (length (fn_params g)) xs)).
Proof.
  intros Var Enough. unfold bindings,actuals,private_body. cbn [fn_params]. unfold Abi.body_params. rewrite Var.
  assert (Join : forall (ps : list (class * name)) (ys : list Values.word), length ps = length ys ->
    combine (ps ++ [(P,va_snapshot)]) (ys ++ [hidden m xs b]) = combine ps ys ++ [((P,va_snapshot),hidden m xs b)]).
  { induction ps; intros [|x ys] Eq; try discriminate; [reflexivity|]. cbn. f_equal. apply IHps. now injection Eq. }
  rewrite Join,fold_left_app; [reflexivity|rewrite length_firstn; lia].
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

Lemma packet w md c l v K ro arrays m xs b rc s u e R args raw g :
  let ps := fn_params g in let n := length ps in let body := private_body g in
  packed rc s u e R args xs raw -> map fst ps = firstn n (map arg_class args) ->
  variadic_func g = true -> (n <= length xs)%nat -> lc_mem l = promoted m xs b ->
  (xs <> [] -> fresh m (packet_request xs) b) -> (xs = [] -> b = 0) ->
  (xs <> [] -> K (Memory.new_id m b) /\ ro (Memory.new_id m b) = true) -> retained_on w md c l v K ro arrays ->
  exists more arr zs, (forall d, K d -> more d) /\ retained_on w md c l v more ro arr /\
    delivered (home_lower w more (lc_mem l) ro v) (fn_params body) (actuals m g xs b) (zs ++ [b;b]) /\
    Forall2 (fetch v b (lc_mem l) n) (params 0 ps) zs.
Proof.
  intros ps n body Given Classes Var Enough Mem Fresh Empty Root Held.
  destruct (keep_prefix w md c l v ro m xs b Mem Fresh n K arrays Held Root Enough)
    as (more & arr & Grow & State & Roots).
  assert (Words : forall i x, nth_error xs i = Some x -> snapshot_word x = true ->
    stored (lc_mem l) (b+8*Z.of_nat (0+i)) x).
  { intros i x At Word. rewrite Mem. destruct xs as [|y ys]; [destruct i; discriminate|].
    exact (stored_word (y::ys) i x b _ At Word). }
  destruct (expand _ _ _ _ _ _ _ _ v b (lc_mem l) n _ Given ps O Classes (Nat.le_refl n) Words Roots)
    as (zs & Fixed & Fetch).
  exists more,arr,zs. split; [exact Grow|]. split; [exact State|]. split; [|exact Fetch].
  unfold body,private_body,actuals. cbn [fn_params]. unfold Abi.body_params. rewrite Var.
  destruct xs as [|x xs].
  - specialize (Empty eq_refl). subst b. apply append_pair; [exact Fixed|left; left; split; [constructor|now left]].
  - apply append_pair; [exact Fixed|]. destruct (Root ltac:(discriminate)) as [Keep Flag].
    left. left. split; [|right; exists (new_id m b); rewrite Flag; split; [reflexivity|now apply Grow]]. cbn [ptr_cap]. rewrite Mem.
    replace (Ro (Memory.new_id m b)) with (object_cap (Memory.new_id m b) (ro (Memory.new_id m b))) by now rewrite Flag.
    eapply (RegionRoot _ _ (new_id m b)). exact (found m (x::xs) b (Fresh ltac:(discriminate)) ltac:(discriminate)).
Qed.
