(** The end helper publishes the only global object. The caller can
    retain it even if no entry root pointed to it before the call. *)
From Stdlib Require Import List Bool String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64File Amd64Checks Amd64Aux Gimso SelectTerms SelectRep SelectRuntime SelectFootprint SelectHeap
  SelectGetterExample SelectImportedExample FunctionImage ImageViews ViewFiles ViewHonest ViewReady ViewCold LockHeap.
From Backend Require Import Amd64GetterCold.
Import ListNotations PublishedData.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition preserves v t := mapped t = mapped v /\ forall x, 48 <= x -> bytes t x = bytes v x.
Lemma starts v : preserves v (start v).
Proof. split; [reflexivity|]. intros x H. unfold start. cbn [set_reg set_bytes bytes]. destruct (Z.eqb_spec x 40); congruence || lia. Qed.
Lemma finishes v : preserves v (finish v).
Proof. split; [reflexivity|]. intros x H. unfold finish. cbn [set_bytes bytes]. destruct (Z.eqb_spec x 40); [lia|]. destruct (Z.ltb_spec x 32); [lia|]. now rewrite andb_false_r. Qed.
Lemma word v t : preserves v t -> forall a, 48 <= a -> same_word v t a.
Proof.
  intros [M E] a A. split; [apply read_at_agree|unfold accessible; now rewrite M].
  intros i I. apply E. lia.
Qed.
Lemma unchanged_heap i D v t name : high_frame D -> preserves v t -> unchanged (W i D) name v t.
Proof.
  intros Dhi [M E] K m ro arr Hist Heap. pose proof (shape _ _ _ _ _ Hist Heap) as S.
  assert (Next : history t m) by (apply (move _ _ _ Hist); intros; [now rewrite M|apply E; lia]).
  split; [exact Next|]. split; [now apply single|].
  split; [intros; exact (rules _ _ _ _ _ _ _ Next S)|].
  split; [intros c H _; exact (apart _ _ _ _ _ _ _ _ H Next S)|].
  split; [intros; exact (away D _ _ _ _ _ Dhi Next S)|].
  intros c H _. exact (local_heap _ _ _ _ _ _ H Next S).
Qed.
Lemma publication i D c v : high_frame D -> high (call_machine c) -> cache_effect (W i D) c end_name v (finish v).
Proof.
  intros Dhi H. unfold cache_effect. change (may_publish (W i D) end_name) with true.
  intros K m ro arr Hist Next Cache Private _ _.
  assert (Heap : heap_on K m ro arr (finish v)) by (apply Private; [reflexivity|intros; now split]).
  pose proof (shape _ _ _ _ _ Next Heap) as S.
  set (flags := fun b => if oid_eqb b (global_id 64) then false else ro b).
  set (more := fun b => K b \/ b = global_id 64).
  assert (Old : forall b, K b -> flags b = ro b).
  { intros b Keep. unfold flags. destruct (oid_eqb _ _) eqn:E; [|reflexivity]. apply oid_eqb_eq in E. subst b. symmetry. now apply S. }
  assert (New : describes more flags (fun _ => 0)) by (intros _; split; reflexivity).
  assert (R : m_regions m = [obj]) by exact (proj1 (proj2 (proj2 Next))).
  exists more,flags,(fun _ => 0). split; [intros b Keep; split; [now left|now apply Old]|].
  split.
  { intros n g flag Entry. destruct (Cache n g flag Entry) as (M & N & C). split; [exact M|]. split; [exact N|].
    destruct (Z.eq_dec (address g) 16) as [At|Not].
    - change (data_cache (w i) n = Some (g,flag)) in Entry. rows_cases i Entry; try discriminate.
      all: intros _ _; split; [reflexivity|]; split; [reflexivity|]; split; [now right|]; split; [reflexivity|]; exists obj; rewrite R; easy.
    - assert (Far : 48 <= address g).
      { change (data_cache (w i) n = Some (g,flag)) in Entry. rows_cases i Entry; cbn [address] in *; lia. }
      rewrite (proj1 (word _ _ (finishes v) _ Far)), (proj1 (word _ _ (finishes v) (address g+8) ltac:(lia))).
      intros A B. destruct (C A B) as (X & Y & Keep & Flag & F). rewrite Old by exact Keep. unfold more. auto 8. }
  split; [intros b r Found; rewrite R in Found; destruct (only_object _ _ Found) as [_ ->]; discriminate|].
  split; [exact (rules _ _ _ _ _ _ _ Next New)|].
  split; [exact (local_heap _ _ _ _ _ _ H Next New)|].
  split; [exact (apart _ _ _ _ _ _ _ _ H Next New)|].
  split; [intros; exact (away D _ _ _ _ _ Dhi Next New)|].
  intros b r _ Found. rewrite R in Found. destruct (only_object _ _ Found) as [_ ->]. discriminate.
Qed.
