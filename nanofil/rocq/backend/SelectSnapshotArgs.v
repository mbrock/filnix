(** A pointer occupies one argument slot but needs two machine words.
    We use the parameter types to count the words and identify the
    slot that supplies each one. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Identity.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Located
  SelectPacket SelectGenericWords SelectVariadicStep SelectSnapshotWords SelectSnapshotKeep.
Import ListNotations.
Local Open Scope Z_scope.

Inductive fetch v b m (n : nat) : Plan.word -> Z -> Prop :=
  | data i k : (i < n)%nat -> (k = W \/ k = L) ->
      fetch v b m n (Wf k (SrcData (Z.of_nat i))) (read_at S64 (m_bytes m) (b+8*Z.of_nat i))
  | aux i : (i < n)%nat -> fetch v b m n (Wf L (SrcAux (Z.of_nat i))) (lower v b i)
  | base : fetch v b m n (Wf L SrcSnapshot) b.

Lemma expand rc s u e R args ys raw v b m n roots : packed rc s u e R args ys raw ->
  forall (ps : list (class * name)) j,
  map fst ps = firstn (length ps) (map arg_class args) -> (j + length ps <= n)%nat ->
  (forall i x, nth_error ys i = Some x -> snapshot_word x = true -> stored m (b+8*Z.of_nat (j+i)) x) ->
  (forall i, (i < n)%nat -> roots (lower v b i) (aux_at m (b+8*Z.of_nat i))) ->
  exists zs, delivered roots ps (firstn (length ps) ys) zs /\
    Forall2 (fetch v b m n) (params (Z.of_nat j) ps) zs.
Proof.
  intro Given. induction Given; intros [|[k id] ps] j Classes Limit Stored Roots;
    try (exists []; split; constructor); try discriminate.
  all: cbn [map fst length firstn arg_class] in Classes; injection Classes as Eq Tail; subst k;
    destruct (IHGiven ps (S j) Tail ltac:(cbn in Limit; lia)
      ltac:(intros i y At Word; replace (S j + i)%nat with (j + S i)%nat by lia; now apply Stored) Roots)
      as (out & Values & Lines).
  all: specialize (Stored O _ eq_refl eq_refl); rewrite Nat.add_0_r in Stored;
    cbn [stored ptr_addr ptr_cap] in Stored; cbn [length] in Limit;
    unfold params in *; cbn [map fst Abi.indexed flat_map snd firstn length app];
    rewrite Nat2Z.inj_succ in Lines.
  - assert (Full : wrap S64 (wrap (SelectMoves.width half) x) = wrap (SelectMoves.width half) x).
    { apply wrap_small. pose proof (wrap_range (SelectMoves.width half) x). destruct half; cbn in *; lia. }
    rewrite Full in Stored. exists (wrap (SelectMoves.width half) x::out). split.
    + destruct half; [rewrite <- (wrap_wrap S32 x) at 1|]; constructor; exact Values.
    + destruct half; constructor; [rewrite <- Stored; apply data; auto; lia|now rewrite Z.add_1_r
                                 |rewrite <- Stored; apply data; auto; lia|now rewrite Z.add_1_r].
  - destruct Stored as [Read Cap]. rewrite wrap_wrap in Read.
    exists (wrap S64 x::lower v b j::out). split.
    + constructor; [rewrite <- Cap; apply Roots; lia|exact Values].
    + constructor; [rewrite <- Read; apply data; auto; lia|]. constructor; [apply aux; lia|now rewrite Z.add_1_r].
Qed.

(** An integer fetched as a pointer gets its address from the data
    word and a zero [[lower]] from the copy. A pointer fetched as an
    integer leaves its capability in the copy. *)
Lemma expand_converted rc s u e R args xs raw v b m n (roots : Z -> cap -> Prop) :
  packed rc s u e R args xs raw -> (forall lw, roots lw CNone <-> lw = 0) ->
  forall ps j ys, Forall (fun p => In (fst p) [W;L;P]) ps ->
  convert ps args xs = Some ys -> (length ps <= length xs)%nat -> (j + length ps <= n)%nat ->
  (forall i x, nth_error xs i = Some x -> snapshot_word x = true -> stored m (b+8*Z.of_nat (j+i)) x) ->
  (forall i z, nth_error xs i = Some (WInt z) -> aux_at m (b+8*Z.of_nat (j+i)) = CNone) ->
  (forall i, (i < n)%nat -> roots (lower v b i) (aux_at m (b+8*Z.of_nat i))) ->
  exists zs, delivered roots ps ys zs /\ Forall2 (fetch v b m n) (params (Z.of_nat j) ps) zs.
Proof.
  intros Given Null. induction Given; intros [|[k id] ps] j ys Types Conv Enough Limit Stored Empty Roots;
    cbn [length] in Enough,Limit; try lia;
    try (injection Conv as <-; exists []; split; constructor).
  all: inversion Types as [|? ? Kind Tail]; subst; cbn [fst] in Kind;
    unfold convert in Conv; cbn [length firstn map combine map2_option fst snd arg_class] in Conv;
    fold (convert ps args xs) in Conv;
    destruct (generic_word _ _ _) as [y|] eqn:Value in Conv; [|discriminate];
    destruct (convert ps args xs) as [more|] eqn:Next in Conv; [|discriminate]; injection Conv as <-;
    destruct (IHGiven ps (S j) more Tail Next ltac:(lia) ltac:(lia)
      ltac:(intros i z At Word; replace (S j + i)%nat with (j + S i)%nat by lia; now apply Stored)
      ltac:(intros i z At; replace (S j + i)%nat with (j + S i)%nat by lia; now apply (Empty (S i) z)) Roots)
      as (out & Values & Lines).
  all: specialize (Stored O _ eq_refl eq_refl); rewrite Nat.add_0_r in Stored;
    cbn [stored ptr_addr ptr_cap] in Stored; unfold params in *;
    cbn [map fst Abi.indexed flat_map snd firstn length app]; rewrite Nat2Z.inj_succ,<- Z.add_1_r in Lines.
  - assert (Full : wrap S64 (wrap (SelectMoves.width half) x) = wrap (SelectMoves.width half) x).
    { apply wrap_small. pose proof (wrap_range (SelectMoves.width half) x). destruct half; cbn in *; lia. }
    rewrite Full in Stored. specialize (Empty O _ eq_refl). rewrite Nat.add_0_r in Empty.
    specialize (Roots j ltac:(lia)). rewrite Empty in Roots.
    destruct (one_conversion roots (if half then W else L) k (WInt (wrap (SelectMoves.width half) x))
      (wrap (SelectMoves.width half) x) (lower v b j) id ps more out (proj2 (Null 0) eq_refl)
      ltac:(destruct half; split; [reflexivity|split; [now apply Null|apply wrap_wrap]
        |reflexivity|split; [now apply Null|apply wrap_wrap]]) Kind Values) as (z & Same & Fixed).
    rewrite Value in Same. injection Same as <-. eexists. split; [exact Fixed|].
    destruct Kind as [<-|[<-|[<-|[]]]]; constructor; try exact Lines;
      [rewrite <- Stored; apply data; auto; lia|rewrite <- Stored; apply data; auto; lia|
       rewrite <- Stored; apply data; auto; lia|constructor; [apply aux; lia|exact Lines]].
  - destruct Stored as [Read Cap]. rewrite wrap_wrap in Read.
    destruct (one_conversion roots P k (WPtr (mkPtr (wrap S64 x) cap)) (wrap S64 x) (lower v b j)
      id ps more out (proj2 (Null 0) eq_refl) ltac:(split; [reflexivity|cbn; rewrite <- Cap; apply Roots; lia])
      Kind Values) as (z & Same & Fixed).
    rewrite Value in Same. injection Same as <-. eexists. split; [exact Fixed|].
    destruct Kind as [<-|[<-|[<-|[]]]]; constructor; try exact Lines;
      [rewrite <- Read; apply data; auto; lia|rewrite <- Read; apply data; auto; lia|
       rewrite <- Read; apply data; auto; lia|constructor; [apply aux; lia|exact Lines]].
Qed.
