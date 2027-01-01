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
Lemma fixed_header v t : function_header v 40976 ->
  (forall a, 40960 <= a <= 40968 -> same_word v t a) -> function_header t 40976.
Proof.
  intros (B & A & M & L & N & U) S.
  destruct (S (40976-16) ltac:(lia)) as [E F], (S (40976-8) ltac:(lia)) as [G H].
  unfold word_at in *. unfold function_header. now rewrite E,F,G,H.
Qed.
Lemma unchanged_heap packet imports i D v t name : high_frame D -> preserves v t -> unchanged (world_for packet imports i D) name v t.
Proof.
  intros Dhi Keep K m ro arr Rep NoneIssued Heap. pose proof (underlying packet v m Rep) as Hist.
  pose proof (shape _ _ _ _ _ Hist Heap) as S. destruct Keep as [M E].
  assert (Next : history t m) by (apply (move _ _ _ Hist); intros; [now rewrite M|apply E; lia]).
  split.
  { destruct packet; [|exact Next]. split; [exact Next|].
    apply (fixed_header _ _ (proj2 Rep)). intros a A. apply word; [now split|lia]. }
  split; [exact (single _ _ _ _ _ Next S NoneIssued)|].
  split; [exact NoneIssued|]. split; [intros k j Held; contradiction (NoneIssued k j Held)|].
  split; [intros; exact (rules _ _ _ _ _ _ _ Next S NoneIssued)|].
  split; [intros c H _; exact (apart_by packet imports i D _ _ _ _ _ _ H Next S)|].
  split; [intros; exact (away D _ _ _ _ _ Dhi Next S NoneIssued)|].
  intros c H _. exact (local_heap _ _ _ _ _ _ H Next S NoneIssued).
Qed.
Lemma publication packet imports i D c v : high_frame D -> high (call_machine c) -> cache_effect (world_for packet imports i D) c end_name v (finish v).
Proof.
  intros Dhi H. unfold cache_effect. change (may_publish (world_for packet imports i D) end_name) with true.
  intros K m ro arr Hist Rep Cache Private _ (_ & _ & _ & NoneIssued & _). pose proof (underlying packet _ m Rep) as Next.
  assert (Heap : heap_on K m ro arr (finish v)) by (apply Private; [reflexivity|intros; now split]).
  pose proof (shape _ _ _ _ _ Next Heap) as S.
  set (flags := fun b => if oid_eqb b (global_id 64) then false else ro b).
  set (more := grow K (global_id 64)).
  assert (Old : forall b, K b -> flags b = ro b).
  { intros b Keep. unfold flags. destruct (oid_eqb _ _) eqn:E; [|reflexivity]. apply oid_eqb_eq in E. subst b. symmetry. now apply S. }
  assert (New : describes more flags (fun _ => 0)) by (intros _; split; reflexivity).
  assert (R : m_regions m = [obj]) by exact (proj1 (proj2 (proj2 Next))).
  exists more,flags,(fun _ => 0). split; [intros b Keep; split; [now left|now apply Old]|].
  split; [intros k j Held; exact Held|].
  split.
  { intros n g flag Entry. destruct (Cache n g flag Entry) as (M & N & C). split; [exact M|]. split; [exact N|].
    destruct (Z.eq_dec (address g) 16) as [At|Not].
    - change (data_cache (w i) n = Some (g,flag)) in Entry. rows_cases i Entry; try discriminate.
      all: intros _ _; split; [reflexivity|]; split; [reflexivity|]; split; [now right|]; split; [reflexivity|]; exists obj; rewrite R; easy.
    - assert (Far : 48 <= address g).
      { change (data_cache (w i) n = Some (g,flag)) in Entry. rows_cases i Entry; cbn [address] in *; lia. }
      rewrite (proj1 (word _ _ (finishes v) _ Far)), (proj1 (word _ _ (finishes v) (address g+8) ltac:(lia))).
      intros A B. destruct (C A B) as (X & Y & Keep & Flag & F). rewrite Old by exact Keep. unfold more. cbn [grow members]. auto 8. }
  split; [intros b r Found; rewrite R in Found; destruct (only_object _ _ Found) as [_ ->]; discriminate|].
  split; [exact (rules _ _ _ _ _ _ _ Next New NoneIssued)|].
  split; [exact (local_heap _ _ _ _ _ _ H Next New NoneIssued)|].
  split; [exact (apart_by packet imports i D _ _ _ _ _ _ H Next New)|].
  split; [intros; exact (away D _ _ _ _ _ Dhi Next New NoneIssued)|].
  intros b r _ Found. rewrite R in Found. destruct (only_object _ _ Found) as [_ ->]. discriminate.
Qed.
