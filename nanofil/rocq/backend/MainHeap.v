(** The argument vector and its shadow lie outside the stack and
    thread buffer. A private write therefore preserves both. *)
From Stdlib Require Import List ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Checks Amd64Aux Amd64Published
  Amd64NativeHeap SelectRep SelectHeap SelectFootprint SelectRuntime SelectTerms ImageViews SelectCrossEdge.
From Backend Require SelectStoreHeap.
From Backend Require Import MainFiles MainReplay MainCells MainSpace.
Import ListNotations.
Local Open Scope Z_scope.
Definition area x := 12272 <= x < 12304 \/ 12416 <= x < 12432.
Definition intact v := forall x, area x -> bytes v x = bytes initial x /\ mapped v x = true.
Lemma slot v x : intact v -> x = 12280 \/ x = 12416 \/ x = 12424 ->
  accessible S64 x v = true /\ read_at S64 (bytes v) x = read_at S64 (bytes initial) x.
Proof.
  intros H X. split.
  - apply all_mapped_spec. intros i I. change (0 <= i < 8) in I. apply H. unfold area. lia.
  - apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply H. unfold area. lia.
Qed.
Lemma initial_header : header_at (set_reg S64 RCX 12288 initial) 12288 region0 false.
Proof. constructor; vm_compute; easy. Qed.
Lemma payload x : 12288 <= x < 12304 -> bytes initial x = m_bytes mem0 x /\ 0 <= m_bytes mem0 x < 256.
Proof.
  assert (T : forallb (fun k => let x := 12288+Z.of_nat k in
    (bytes initial x =? m_bytes mem0 x) && (0 <=? m_bytes mem0 x) && (m_bytes mem0 x <? 256)) (seq 0 16) = true)
    by (vm_compute; reflexivity).
  intro X. apply forallb_forall with (x:=Z.to_nat (x-12288)) in T; [|apply in_seq; lia].
  rewrite Z2Nat.id in T by lia. replace (12288+(x-12288)) with x in T by lia.
  rewrite !Bool.andb_true_iff,Z.eqb_eq,Z.leb_le,Z.ltb_lt in T. tauto.
Qed.
Lemma no_box v a q : intact v -> ~ box_at mem0 (arrays_of initial) v argv a q.
Proof.
  intros H (r & At & P & _ & Even & Tag). destruct (only mem0 _ _ eq_refl At) as [_ ->].
  change (read_at S64 (bytes v) (12416+(a-12288)) = q+1) in Tag.
  pose proof (positions _ P). rewrite (proj2 (slot _ (12416+(a-12288)) H ltac:(lia))) in Tag.
  destruct H0 as [->| ->]; [change (12288 = q+1) in Tag|change (0 = q+1) in Tag];
    pose proof (Z.div_mod q 16 ltac:(lia)); lia.
Qed.
Lemma heap v : mapped v = mapped initial -> intact v -> heap_on keep mem0 writable (arrays_of initial) v.
Proof.
  intros M H. constructor; cbn [members keep plain].
  - intros i r -> At. destruct (only mem0 _ _ eq_refl At) as [_ ->].
    eapply SelectStoreHeap.header_same; [exact M| |exact initial_header]. intros x X. apply H. unfold area. change (12288-16 <= x < 12288) in X. lia.
  - intros i r d t -> -> _ _ N. contradiction.
  - intros i r -> At x X. destruct (only mem0 _ _ eq_refl At) as [_ ->]. change (12288 <= x < 12304) in X.
    assert (A : area x) by (left; lia). rewrite (proj1 (H x A)). now apply payload.
  - intros i r -> At x X. destruct (only mem0 _ _ eq_refl At) as [_ ->]. apply H. left. change (12288 <= x < 12304) in X. lia.
  - intros i r -> At. destruct (slot v 12280 H (or_introl eq_refl)) as [Read Eq].
    exact (conj Read (f_equal (fun z => z mod 2^48) Eq)).
  - intros i r -> At x [_ X] d t -> A. destruct (only mem0 _ _ eq_refl At) as [_ ->],(only mem0 _ _ eq_refl A) as [_ ->].
    change (12416 <= x < 12416+16) in X. split; [right; change (12304 <= x); lia|contradiction].
  - intros i r -> At a P. destruct (only mem0 _ _ eq_refl At) as [_ ->].
    change (shadow_on keep mem0 writable v 12416 12288 a). unfold shadow_on. cbn iota zeta.
    pose proof (positions _ P). destruct (slot v (12416+(a-12288)) H ltac:(lia)) as [Read Eq]. rewrite Eq.
    split; [lia|]. split; [change (12416+(a-12288)+8 <= 2^64); lia|]. split; [exact Read|].
    destruct H0 as [->| ->]; split; [reflexivity| |reflexivity|]; split; [reflexivity| |reflexivity|]; left; left; split.
    + exact (RegionRoot mem0 writable argv region0 eq_refl).
    + right. exists argv. now split.
    + exact (EmptyRoot mem0 writable).
    + now left.
  - intros i r -> At _. destruct (only mem0 _ _ eq_refl At) as [_ ->]. reflexivity.
  - intros i a q -> Box. contradiction (no_box _ _ _ H Box).
  - intros k i Bad. contradiction.
  - intros k i h j Bad. contradiction.
  - intros x (k & i & Bad & _). contradiction.
Qed.
Lemma private : private_heap initial keep mem0 writable (arrays_of initial) initial.
Proof.
  intros t M P. apply heap; [exact M|]. intros x X. unfold area in X. split.
  - apply P. change (~ (98304 <= x < 132424 \/ 144 <= x < 152 \/ 256 <= x < 768)). lia.
  - rewrite M. change ((x <? 2^47-16) = true). apply Z.ltb_lt. lia.
Qed.
