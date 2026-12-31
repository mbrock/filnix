(** A machine word can represent an integer or a pointer with no
    [[capability]]. We relate both interpretations of each copied word
    to the snapshot in the new heap region. *)
From Stdlib Require Import List Bool String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Identity.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64File Amd64Checks Amd64Aux Gimso SelectTerms SelectRep SelectRuntime SelectFootprint SelectHeap
  SelectGetterExample SelectImportedExample ImageViews ViewCold LockHeap LockPublish LockHelpers
  Amd64GetterCold Amd64AuditRegisters Amd64AuditTransfer.
From Backend Require Import JointFiles JointWorld JointBase JointHeap JointPublish JointCopy.
Import ListNotations PublishedData.
Local Open Scope Z_scope.
Definition plain z x := x = WInt z \/ x = WPtr (mkPtr z CNone).
Lemma plain_word v m K ro i x z : history v m -> can_copy v = true ->
  word_at v (packet v (reg64_at v RDI) (8 * Z.of_nat i) false) = z ->
  word_at v (packet v (reg64_at v RDI) (8 * Z.of_nat i) true) = 0 -> packet_word K m ro v i x -> plain z x.
Proof.
  intros H A <- E. unfold packet_word,FileCall.packet_word. cbn zeta. unfold word_at,packet in *. rewrite E.
  destruct x; try contradiction.
  - intros [-> _]. now left.
  - intros [-> Lower]. right. rewrite (zero v m H A K ro _ Lower) in * || idtac.
    pose proof (zero v m H A K ro _ Lower) as Z0. destruct p. cbn in Z0. now subst.
Qed.
Definition next m xs := snapshot_values xs 81920 (allocated m q 81920).
Lemma lookup v m xs i r : history v m -> can_copy v = true -> object_region i (m_regions (next m xs)) = Some r ->
  (i=sid /\ r=snap) \/ object_region i (m_regions m) = Some r.
Proof.
  intros H A. unfold next. rewrite snapshot_values_regions. cbn [allocated m_regions object_region r_id].
  rewrite (slot v m H A). destruct (oid_eqb sid i) eqn:E.
  - apply oid_eqb_eq in E. subst i. intros [= <-]. now left.
  - rewrite lookup_retire. destruct (object_region i _) as [u|] eqn:R; [|discriminate]. intros [= <-]. right. unfold retire. now rewrite (spared v m H A _ _ R).
Qed.
Lemma copied v m x y : history v m -> can_copy v = true -> plain (word_at v 256) x -> plain (word_at v 264) y ->
  history (copy v) (next m [x;y]).
Proof.
  intros H A X Y. constructor.
  - intros a R. rewrite outside by (unfold fixed in R; lia). exact (fixed_bytes _ _ H a R).
  - exact (low _ _ H).
  - intros a R. rewrite outside by lia. now apply (head_bytes _ _ H).
  - unfold next. rewrite snapshot_values_regions. exact (lookup_old _ q 81920 _ _ (global _ _ H)).
  - intros i r R. destruct (lookup v m _ _ _ H A R) as [[-> ->]|Old]; [right; right; split; [reflexivity|split; [reflexivity|apply mark]]|].
    destruct (before _ _ H A _ _ Old) as [[G _]|L]; auto.
  - intros a R. destruct (payload _ _ H a R) as (B & Bound & Aux & Atom).
    unfold copy. cbn [set_reg set_bytes bytes]. assert (Not : (81904 <=? a) && (a <? 81920) = false) by (rewrite andb_false_iff,Z.leb_gt,Z.ltb_ge; unfold data in R; lia).
    rewrite Not. unfold next. destruct X as [->| ->],Y as [->| ->];
      cbn [snapshot_values store_aux store_bytes m_bytes m_aux atomic_address allocated];
      change (req_extent q) with 16; unfold write_at,write_bytes; change (Z.of_nat (size_bytes S64)) with 8;
      change (81920+8) with 81928; rewrite B,Aux,Atom;
      repeat match goal with |- context [if ?k then _ else _] => destruct k eqn:? end;
      try solve [split; [reflexivity|split; [first [assumption|apply Z.mod_pos_bound; lia]|now split]]];
      repeat match goal with E : (_ && _) = true |- _ => rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in E
        | E : (_ && _) = false |- _ => rewrite andb_false_iff,Z.leb_gt,Z.ltb_ge in E end; lia.
Qed.
