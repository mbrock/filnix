(** The promotion helper needs a fresh destination for two words.
    We check that the slot is free and that copying the packet preserves
    every byte outside its header and payload. *)
From Stdlib Require Import List Bool String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Identity.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64File Amd64Checks Amd64Aux Gimso SelectTerms SelectRep SelectRuntime SelectFootprint SelectHeap
  SelectGetterExample SelectImportedExample ImageViews ViewCold LockHeap LockPublish LockHelpers
  Amd64GetterCold Amd64AuditRegisters Amd64AuditTransfer.
From Backend Require Import JointFiles JointWorld JointBase JointHeap JointPublish.
Import ListNotations PublishedData.
Local Open Scope Z_scope.
Lemma outside v x : x < 81904 \/ 81936 <= x -> bytes (copy v) x = bytes v x.
Proof.
  intro X. unfold copy. cbn [set_reg bytes set_bytes]. destruct (_ && _) eqn:E.
  - rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in E. lia.
  - unfold write_at. rewrite !write_bytes_outside by (change (Z.of_nat (size_bytes S64)) with 8; lia). reflexivity.
Qed.
Lemma words v x : x+8 <= 81904 \/ 81936 <= x -> same_word v (copy v) x.
Proof. intro X. split; [apply read_at_agree; intros i I; apply outside; change (0 <= i < 8) in I; lia|reflexivity]. Qed.
Lemma mark v : stamped (copy v).
Proof. intros x X. unfold copy. cbn [set_reg bytes set_bytes]. rewrite (proj2 (Z.leb_le _ _) (proj1 X)),(proj2 (Z.ltb_lt _ _) (proj2 X)). reflexivity. Qed.
Lemma fits v : can_copy v = true -> reg64_at v RDI = 128 /\ reg64_at v RSI = 16 /\ 98304 <= stack v /\
  word_at v 512 = 0 /\ word_at v 520 = 0 /\ bytes v 81918 = 0.
Proof. unfold can_copy. rewrite !andb_true_iff,!Z.eqb_eq,Z.leb_le. tauto. Qed.
Lemma before v m : history v m -> can_copy v = true -> forall i r, object_region i (m_regions m) = Some r ->
  (i = global_id 64 /\ r = obj) \/ 2^47 <= Values.addr i.
Proof.
  intros H A i r R. destruct (regions _ _ H _ _ R) as [->|[L|(_ & _ & Mark)]]; [|now right|].
  - rewrite (global _ _ H) in R. injection R as <-. now left.
  - destruct (fits _ A) as (_ & _ & _ & _ & _ & Empty). rewrite Mark in Empty by lia. discriminate.
Qed.
Definition q := heap_req 16 16.
Section Grant.
Variable v : machine.
Variable m : Memory.mem.
Hypothesis H : history v m.
Hypothesis A : can_copy v = true.
Lemma slot : new_id m 81920 = sid.
Proof.
  assert (Free : forall i r, object_region i (m_regions m) = Some r -> Values.addr i <> 81920).
  { intros i r R. destruct (before _ _ H A _ _ R) as [[-> _]|L]; [discriminate|lia]. }
  unfold new_id,sid. f_equal. revert Free. generalize (m_regions m). induction l as [|r rs IH]; [reflexivity|].
  cbn [object_region next_at]. intro Free. destruct (81920 =? r_base r) eqn:E.
  - apply Z.eqb_eq in E. exfalso. apply (Free (r_id r) r); [now rewrite oid_eqb_refl|now symmetry].
  - apply IH. intros i t R. destruct (oid_eqb (r_id r) i) eqn:F.
    + apply oid_eqb_eq in F. subst i. apply Z.eqb_neq in E. now symmetry.
    + apply (Free i t). now rewrite F.
Qed.
Lemma miss i r : object_region i (m_regions m) = Some r -> collision q 81920 r = false.
Proof.
  intro R. destruct (before _ _ H A _ _ R) as [[-> ->]|L]; [reflexivity|].
  unfold collision,r_base. rewrite (proj1 (lookup_id _ _ _ R)). change (req_extent q) with 16.
  rewrite (proj2 (Z.eqb_neq 81920 (Values.addr i)) ltac:(lia)),(proj2 (Z.ltb_ge (Values.addr i) (81920+16)) ltac:(lia)). now rewrite andb_false_r.
Qed.
Lemma spared i r : object_region i (m_regions m) = Some r -> victim q 81920 r = false.
Proof. intro R. unfold victim. rewrite (miss _ _ R). destruct (r_kind r),(r_life r); reflexivity. Qed.
Lemma zero K ro c : no_handles K -> lower_on K m ro v 0 c -> c = CNone.
Proof.
  intros NoneIssued [[[Root _]|(b & r & R & _ & _ & _ & [[E _]|[_ [Head _]]])]|[(n & _ & Range & _)|[(b & _ & Eq & Range & _)|(k & i & _ & _ & Held)]]].
  - inversion Root; subst; auto. match goal with R : object_region _ _ = Some _ |- _ => destruct (before _ _ H A _ _ R) as [[Eq _]|L]; [subst; discriminate|lia] end.
  - destruct (before _ _ H A _ _ R) as [[-> _]|L]; [discriminate|lia].
  - pose proof (lower_range _ _ _ _ Head). lia.
  - lia.
  - lia.
  - contradiction (NoneIssued k i Held).
Qed.
End Grant.
