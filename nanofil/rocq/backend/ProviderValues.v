(** The provider can inspect the [[snapshot]] without knowing the
    caller's registers. The fixed prefix determines which arguments
    need a second word for their [[lower]]. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Identity.
From Backend Require Import SelectFootprint Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Located
  SelectRep SelectRetained SelectPacket SelectGenericWords SelectVariadicStep SelectSnapshotWords
  SelectSnapshotKeep SelectSnapshotArgs SelectSnapshotReceive SelectGenericSend.
From Backend Require PacketRoot.
Import ListNotations.
Local Open Scope Z_scope.

Lemma prefix c R u v b m n roots args : forall ys pos, packet_at c R u pos args ys ->
  forall (ps : list (class * name)) j,
  map fst ps = firstn (length ps) (map arg_class args) -> (j + length ps <= n)%nat ->
  (forall i x, nth_error ys i = Some x -> snapshot_word x = true -> stored m (b+8*Z.of_nat (j+i)) x) ->
  (forall i, (i < n)%nat -> roots (lower v b i) (aux_at m (b+8*Z.of_nat i))) ->
  exists zs, delivered roots ps (firstn (length ps) ys) zs /\
    Forall2 (fetch v b m n) (params (Z.of_nat j) ps) zs.
Proof.
  induction args as [|[k src] args IH]; intros [|x ys] pos Given [|[t id] ps] j Classes Limit Stored Roots;
    try contradiction; try (exists []; split; constructor); try discriminate.
  destruct Given as ((z & lw & [Read _] & Desc) & Tail).
  cbn [map fst length firstn arg_class] in Classes. injection Classes as Eq Rest. subst t.
  destruct (IH ys _ Tail ps (S j) Rest ltac:(cbn in Limit; lia)
    ltac:(intros i y At Word; replace (S j + i)%nat with (j + S i)%nat by lia; now apply Stored) Roots)
    as (out & Values & Lines).
  unfold params in *. rewrite Nat2Z.inj_succ,<- Z.add_1_r in Lines. cbn [length] in Limit.
  destruct k,x as [x|[x cp]|]; try contradiction;
    specialize (Stored O _ eq_refl eq_refl); rewrite Nat.add_0_r in Stored;
    cbn [stored ptr_addr ptr_cap] in Stored;
    cbn [map fst Abi.indexed flat_map snd firstn length app].
  all: destruct Desc as [Addr Other]; cbn [ptr_addr] in Addr; rewrite Addr in Read;
    assert (Full : wrap S64 x = x) by (apply wrap_small; rewrite <- Read; apply read_at_range);
    rewrite Full in Stored.
  - exists (x::out). split; [rewrite <- (proj2 Other) at 1; constructor; exact Values|].
    constructor; [rewrite <- Stored; apply data; auto; lia|exact Lines].
  - exists (x::out). split; [constructor; exact Values|].
    constructor; [rewrite <- Stored; apply data; auto; lia|exact Lines].
  - destruct Stored as [Word Cap]. exists (x::lower v b j::out). split.
    + constructor; [rewrite <- Cap; apply Roots; lia|exact Values].
    + constructor; [rewrite <- Word; apply data; auto; lia|]. constructor; [apply aux; lia|exact Lines].
Qed.

From Backend Require Import Amd64Checks Amd64NativeHeap SelectTerms SelectHomes SelectFlow SelectRuntime SelectVariadicStep.
From Backend Require PacketFacts.

(** The private body receives the address and lower of the copy as its
    last argument. The empty packet supplies two zero words instead. *)
Lemma values w md c l v (K : tracked) ro arrays b before flags args :
  let g := call_function c in let xs := call_arguments c in let m := call_memory c in
  let ps := fn_params g in let n := length ps in let body := private_body g in
  PacketRoot.cells w c before flags args -> variadic_func g = true -> lc_mem l = promoted m xs b ->
  (xs <> [] -> fresh m (packet_request xs) b) -> (xs = [] -> b = 0) ->
  (xs <> [] -> K (Memory.new_id m b) /\ ro (Memory.new_id m b) = true) -> retained_on w md c l v K ro arrays ->
  exists (more : tracked) arr zs, (forall d, K d -> more d) /\ (forall k i, handles K k i -> handles more k i) /\
    (forall d e, object_region d (m_regions (lc_mem l)) = Some (mkRegion d e Stack Live) -> more d -> K d) /\
    retained_on w md c l v more ro arr /\
    SelectGenericWords.delivered (home_lower w more (lc_mem l) ro v) (fn_params body) (firstn n xs ++ [hidden m xs b]) (zs ++ [b;b]) /\
    Forall2 (fetch v b (lc_mem l) n) (params 0 ps) zs.
Proof.
  intros g xs m ps n body (([Len _] & Classes & _) & _ & Given & _) Var Mem Fresh Empty Root Held.
  destruct (PacketFacts.described _ _ _ _ _ _ Given) as [_ Canon].
  pose proof (Forall2_length Canon) as Size. rewrite length_map in Size.
  assert (Enough : (n <= length xs)%nat) by (unfold n,ps,g,xs; lia).
  destruct (keep_prefix w md c l v ro m xs b Mem Fresh n K arrays Held Root Enough)
    as (more & arr & Grow & Handles & Prior & State & Roots).
  assert (Words : forall i x, nth_error xs i = Some x -> snapshot_word x = true ->
    stored (lc_mem l) (b+8*Z.of_nat (0+i)) x).
  { intros i x At Word. rewrite Mem. destruct xs as [|y tail]; [destruct i; discriminate|].
    exact (stored_word (y::tail) i x b _ At Word). }
  destruct (prefix _ _ _ v b (lc_mem l) n _ args _ _ Given ps O Classes (Nat.le_refl n) Words Roots)
    as (zs & Fixed & Fetch).
  exists more,arr,zs. split; [exact Grow|]. split; [exact Handles|]. split; [exact Prior|]. split; [exact State|]. split; [|exact Fetch].
  unfold body,private_body. cbn [fn_params]. unfold Abi.body_params. rewrite Var.
  fold xs in Fixed. destruct xs as [|x xs].
  - specialize (Empty eq_refl). subst b. apply append_pair; [exact Fixed|left; left; split; [constructor|now left]].
  - apply append_pair; [exact Fixed|]. destruct (Root ltac:(discriminate)) as [Keep Flag].
    left. left. split; [|right; exists (new_id m b); rewrite Flag; split; [reflexivity|now apply Grow]]. cbn [ptr_cap]. rewrite Mem.
    replace (Ro (Memory.new_id m b)) with (object_cap (Memory.new_id m b) (ro (Memory.new_id m b))) by now rewrite Flag.
    eapply (RegionRoot _ _ (new_id m b)). exact (found m (x::xs) b (Fresh ltac:(discriminate)) ltac:(discriminate)).
Qed.
