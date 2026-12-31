(** The provider can inspect the [[snapshot]] without knowing the
    caller's registers. The fixed prefix determines which arguments
    need a second word for their [[lower]]. The packet-indexed handler
    will use this proof. No top-level theorem uses it yet. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Identity ExternalMachine.
From Backend Require Import SelectFootprint Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Located
  SelectRep SelectRetained SelectPacket SelectGenericWords SelectVariadicStep SelectSnapshotWords
  SelectSnapshotKeep SelectSnapshotArgs SelectSnapshotReceive SelectGenericSend.
From Backend Require PacketRoot.
Import ListNotations.
Local Open Scope Z_scope.

From Backend Require Import SelectSnapshotPacket SelectImport.
From Backend Require BufferEntry SelectGenericLocal.

(** The named arguments consume only the prefix of the saved packet. *)
Lemma prefix c R u v b m n (roots : Z -> cap -> Prop) args : forall xs pos, packet_at c R u pos args xs -> (forall lw, roots lw CNone <-> lw = 0) ->
  forall ps j ys, Forall (fun p => In (fst p) [W;L;P]) ps ->
  convert ps args xs = Some ys -> (length ps <= length xs)%nat -> (j + length ps <= n)%nat ->
  (forall i x, nth_error xs i = Some x -> snapshot_word x = true -> stored m (b+8*Z.of_nat (j+i)) x) ->
  (forall i z, nth_error xs i = Some (WInt z) -> aux_at m (b+8*Z.of_nat (j+i)) = CNone) ->
  (forall i, (i < n)%nat -> roots (lower v b i) (aux_at m (b+8*Z.of_nat i))) ->
  exists zs, delivered roots ps ys zs /\ Forall2 (fetch v b m n) (params (Z.of_nat j) ps) zs.
Proof.
  induction args as [|[src val] args IH]; intros [|x xs] pos Given Null [|[k id] ps] j ys Types Conv Enough Limit Stored Empty Roots; try contradiction;
    cbn [length] in Enough,Limit; try lia;
    try (injection Conv as <-; exists []; split; constructor).
  all: inversion Types as [|? ? Kind Tail]; subst; cbn [fst] in Kind;
    unfold convert in Conv; cbn [length firstn map combine map2_option fst snd arg_class] in Conv;
    fold (convert ps args xs) in Conv;
    destruct (generic_word _ _ _) as [y|] eqn:Value in Conv; [|discriminate];
    destruct (convert ps args xs) as [more|] eqn:Next in Conv; [|discriminate]; injection Conv as <-;
    destruct (IH xs _ (proj2 Given) Null ps (S j) more Tail Next ltac:(lia) ltac:(lia)
      ltac:(intros i z At Word; replace (S j + i)%nat with (j + S i)%nat by lia; now apply Stored)
      ltac:(intros i z At; replace (S j + i)%nat with (j + S i)%nat by lia; now apply (Empty (S i) z)) Roots)
      as (out & Values & Lines).
  destruct Given as ((z & lw & [Read _] & Desc) & _).
  assert (Word : snapshot_word x = true) by (destruct src,x; try contradiction; reflexivity).
  specialize (Stored O _ eq_refl Word). rewrite Nat.add_0_r in Stored.
  unfold params in *. cbn [map fst Abi.indexed flat_map snd firstn length app].
  rewrite Nat2Z.inj_succ,<- Z.add_1_r in Lines.
  assert (Cell : describes roots src x (read_at S64 (m_bytes m) (b+8*Z.of_nat j)) (lower v b j)).
  { specialize (Roots j ltac:(lia)). destruct src,x as [a|[a cp]|]; try contradiction;
      destruct Desc as [-> Other]; cbn [stored ptr_addr ptr_cap] in Stored,Read;
      assert (Full : wrap S64 a = a) by (apply wrap_small; rewrite <- Read; apply read_at_range);
      rewrite Full in Stored.
    1,2: specialize (Empty O _ eq_refl); rewrite Nat.add_0_r in Empty; rewrite Empty in Roots;
      split; [exact Stored|split; [now apply Null|exact (proj2 Other)]].
    destruct Stored as [Data Cap]. split; [exact Data|now rewrite Cap in Roots]. }
  destruct (one_conversion _ _ _ _ _ _ id _ _ _ (proj2 (Null 0) eq_refl) Cell Kind Values)
    as (z' & Same & Fixed). rewrite Value in Same. injection Same as <-.
  eexists. split; [exact Fixed|]. destruct Kind as [<-|[<-|[<-|[]]]]; constructor; try exact Lines;
    [apply data; auto; lia|apply data; auto; lia|apply data; auto; lia|constructor; [apply aux; lia|exact Lines]].
Qed.
From Backend Require Import Amd64Checks Amd64NativeHeap SelectTerms SelectHomes SelectFlow SelectRuntime SelectVariadicStep.
From Backend Require PacketFacts.

(** The private body receives the address and lower of the copy as its
    last argument. The empty packet supplies two zero words instead. *)
Lemma values w md c l v (K : tracked) ro arrays b before flags site ys conv :
  let g := call_function c in let xs := call_arguments c in let m := call_memory c in
  let ps := fn_params g in let n := length ps in let body := private_body g in
  BufferEntry.cells w c before flags site ys conv -> Forall (fun p => In (fst p) [W;L;P]) ps -> variadic_func g = true ->
  lc_mem l = SelectVariadicStep.promoted m xs b ->
  (xs <> [] -> fresh m (packet_request xs) b) -> (xs = [] -> b = 0) ->
  (xs <> [] -> K (Memory.new_id m b) /\ ro (Memory.new_id m b) = true) -> retained_on w md c l v K ro arrays ->
  exists (more : tracked) arr zs, (forall d, K d -> more d) /\ (forall k i, handles K k i -> handles more k i) /\
    (forall d e, object_region d (m_regions (lc_mem l)) = Some (mkRegion d e Stack Live) -> more d -> K d) /\
    retained_on w md c l v more ro arr /\
    SelectGenericWords.delivered (home_lower w more (lc_mem l) ro v) (fn_params body) (ys ++ [hidden m xs b]) (zs ++ [b;b]) /\
    Forall2 (fetch v b (lc_mem l) n) (params 0 ps) zs.
Proof.
  intros g xs m ps n body (_ & Len & Call & _ & Given & _) Types Var Mem Fresh Empty Root Held.
  destruct (PacketFacts.described _ _ _ _ _ _ Given) as [_ Canon].
  pose proof (Forall2_length Canon) as Size. rewrite length_map in Size. unfold buffer_args in Size. rewrite length_map in Size.
  assert (Enough : (n <= length xs)%nat) by (unfold n,ps,g,xs; lia).
  destruct (keep_prefix w md c l v ro m xs b Mem Fresh n K arrays Held Root Enough)
    as (more & arr & Grow & Handles & Prior & State & Roots).
  assert (Words : forall i x, nth_error xs i = Some x -> snapshot_word x = true ->
    stored (lc_mem l) (b+8*Z.of_nat (0+i)) x).
  { intros i x At Word. rewrite Mem. destruct xs as [|y tail]; [destruct i; discriminate|].
    exact (stored_word (y::tail) i x b _ At Word). }
  assert (Conv : convert ps (buffer_args (site_args site)) xs = Some ys).
  { rewrite SelectGenericLocal.saved_conversion. unfold indirect_call_conv in Call. cbv zeta in Call.
    rewrite length_map, (proj2 (Nat.ltb_ge _ _) Len) in Call.
    match type of Call with context [map2_option ?h ?a ?b] => change (map2_option h a b) with (convert ps (site_args site) xs) in Call end.
    destruct (convert ps (site_args site) xs) eqn:Eq; [|discriminate]. now injection Call as ->. }
  destruct (prefix _ _ _ v b (lc_mem l) n _ _ _ _ Given (null_home w more (lc_mem l) ro v)
    ps O ys Types Conv Enough (Nat.le_refl n) Words ltac:(intros i z At; rewrite Mem;
      apply (integer_shadow m xs b i z); [apply Fresh|exact At]; intros Nil; fold xs in At; rewrite Nil in At; destruct i; discriminate) Roots)
    as (zs & Fixed & Fetch).
  exists more,arr,zs. split; [exact Grow|]. split; [exact Handles|]. split; [exact Prior|]. split; [exact State|]. split; [|exact Fetch].
  unfold body,private_body. cbn [fn_params]. unfold Abi.body_params. rewrite Var.
  destruct xs as [|x xs].
  - specialize (Empty eq_refl). subst b. apply append_pair; [exact Fixed|left; left; split; [constructor|now left]].
  - apply append_pair; [exact Fixed|]. destruct (Root ltac:(discriminate)) as [Keep Flag].
    left. left. split; [|right; exists (new_id m b); rewrite Flag; split; [reflexivity|now apply Grow]]. cbn [ptr_cap]. rewrite Mem.
    replace (Ro (Memory.new_id m b)) with (object_cap (Memory.new_id m b) (ro (Memory.new_id m b))) by now rewrite Flag.
    eapply (RegionRoot _ _ (new_id m b)). exact (found m (x::xs) b (Fresh ltac:(discriminate)) ltac:(discriminate)).
Qed.
