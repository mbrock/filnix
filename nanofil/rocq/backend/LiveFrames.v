(** The image has no compiled provider for a library call. Each getter
    preserves the original caller and its empty registered footprint,
    even while the machine runs in another file. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import SelectTerms SelectRep SelectRuntime SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require NextChoice DirectManifest BufferedOrigin BufferedEvent NativeEntry FastEvent GenericMiss.
From Backend Require Import LiveFiles.
Import ListNotations.
Definition L := NextChoice.links files (DirectManifest.owner providers).
Lemma absent ge n : L ge n = None.
Proof. unfold L, NextChoice.links. destruct (find_fn ge n);reflexivity. Qed.
Lemma frames log rest i j D c how : explains_extended files locate units relocate V L root first log rest i j D c how ->
  (D = empty_frame /\ c = first) /\ Forall (fun r => saved (fst r) = empty_frame /\ parent (fst r) = first) rest.
Proof.
 intro E. induction E; cbn zeta in *.
 - split;[now split|constructor].
 - match goal with R : direct_route _ _ _ _ _ _ |- _ => destruct R as [Bad _]; rewrite absent in Bad; discriminate end.
 - match goal with R : routes _ _ _ _ _ _ |- _ => destruct R as [Bad _]; rewrite absent in Bad; discriminate end.
 - match goal with R : generic_route _ _ _ _ _ _ |- _ => destruct R as [Bad _]; rewrite absent in Bad; discriminate end.
 - split; [apply IHE|constructor; apply IHE].
 - destruct IHE as [_ Rest]. inversion Rest;subst. now split.
 - match goal with R : @FastEvent.fast_roots _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
     destruct (FastEvent.grounded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as (_ & _ & (n & Bad) & _); rewrite absent in Bad;discriminate end.
 - match goal with R : GenericMiss.miss_roots _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
     destruct (GenericMiss.grounded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as (_ & _ & (n & Bad) & _); rewrite absent in Bad;discriminate end.
 - split; [apply IHE|constructor;apply IHE].
 - destruct IHE as [[_ Eq] _]. subst origin. inversion H;discriminate.
 - split; [apply IHE|constructor;apply IHE].
Qed.
Lemma only i D c how : NativeEntry.called_at files locate units relocate V L root first i D c how -> D = empty_frame /\ c = first.
Proof. intros (log & rest & p & _ & _ & E). exact (proj1 (frames _ _ _ _ _ _ _ E)). Qed.
