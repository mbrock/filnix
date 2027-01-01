(** The first read of the global publishes its address in a cache.
    The lock and cache can change without changing the global itself
    or any snapshot the caller keeps. *)
From Stdlib Require Import List Bool String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64File Amd64Checks Amd64Aux Gimso SelectTerms SelectRep SelectRuntime SelectFootprint SelectHeap
  SelectGetterExample SelectImportedExample ImageViews ViewCold LockHeap LockPublish Amd64GetterCold.
From Backend Require Import JointFiles JointWorld JointBase JointHeap.
Import ListNotations PublishedData.
Local Open Scope Z_scope.
Lemma move v t m : history v m -> (forall x, fixed x \/ 48 <= x < 80 \/ 81904 <= x < 81936 -> bytes t x = bytes v x) -> mapped t = mapped v -> history t m.
Proof.
  intros [Fix Low Head Global Regions Data] E Map. constructor; try assumption.
  - intros x X. rewrite E,Map by auto. now apply Fix.
  - now rewrite Map.
  - intros x X. rewrite E by (right; lia). now apply Head.
  - intros i r A. destruct (Regions _ _ A) as [G|[L|(B & C & Stamp)]]; auto. right. right. split; [exact B|]. split; [exact C|]. intros x X. rewrite E by (right; lia). now apply Stamp.
  - intros x X. rewrite E by (right; unfold data in X; lia). now apply Data.
Qed.
Lemma unchanged_heap D v t name : high_frame D -> (t=start v \/ t=finish v) -> unchanged (W D) name v t.
Proof.
  intros DH Step K m ro arr H NoneIssued Heap. pose proof (form _ _ _ _ _ H Heap) as S.
  assert (Next : history t m).
  { apply (move v _ _ H); [|destruct Step as [->| ->]; reflexivity].
    intros x X. unfold fixed in X. destruct Step as [->| ->]; unfold start,finish; cbn [set_reg set_bytes bytes];
      destruct (Z.eqb_spec x 40); try lia; try reflexivity. destruct (Z.ltb_spec x 32); [lia|now rewrite andb_false_r]. }
  split; [exact Next|]. split; [apply (single t _ _ _ _ _ Next S NoneIssued); reflexivity|].
  split; [exact NoneIssued|]. split; [intros k i Held; contradiction (NoneIssued k i Held)|].
  split; [intros; exact (rules _ _ _ _ _ _ _ S NoneIssued)|].
  split; [intros c Hi _; exact (apart D _ _ _ _ _ _ Hi S)|].
  split; [intros; exact (away _ _ _ _ _ _ DH S NoneIssued)|].
  intros c Hi _. exact (local_heap _ _ _ _ _ _ Hi Next S NoneIssued).
Qed.
Lemma publication D c v : high_frame D -> high (call_machine c) -> cache_effect (W D) c end_name v (finish v).
Proof.
  intros DH Hi. unfold cache_effect. change (may_publish (W D) end_name) with true.
  intros K m ro arr Hist Next Cache Private _ (_ & _ & _ & NoneIssued & _).
  assert (Heap : heap_on K m ro arr (finish v)) by (apply Private; [reflexivity|intros; now split]).
  pose proof (form _ _ _ _ _ Next Heap) as S.
  set (flags := fun b => if oid_eqb b (global_id 64) then false else ro b).
  set (more := grow K (global_id 64)).
  assert (Old : forall b, K b -> flags b = ro b).
  { intros b B. unfold flags. destruct (oid_eqb _ _) eqn:E; [|reflexivity]. apply oid_eqb_eq in E. subst b.
    symmetry. destruct (S _ _ B (global _ _ Next)) as [_ [(_ & _ & Flag)|[Bad _]]]; [exact Flag|discriminate]. }
  assert (New : shape m more flags (fun _ => 0)).
  { intros b r [B|E] R; split; try reflexivity.
    - rewrite Old by assumption. exact (proj2 (S _ _ B R)).
    - subst b. rewrite (global _ _ Next) in R. injection R as <-. left. repeat split. }
  exists more,flags,(fun _ => 0). split; [intros b B; split; [now left|now apply Old]|].
  split; [intros k i Held; exact Held|].
  split.
  { intros n g flag Entry. destruct (Cache n g flag Entry) as (M & N & _). split; [exact M|]. split; [exact N|].
    destruct (published_entry _ _ _ Entry) as (_ & -> & ->). intros _ _. split; [reflexivity|]. split; [reflexivity|].
    split; [now right|]. split; [reflexivity|]. exists obj. split; [exact (global _ _ Next)|easy]. }
  split.
  { intros b r R Dead. unfold flags. destruct (oid_eqb _ _) eqn:E; [|reflexivity]. apply oid_eqb_eq in E. subst b.
    rewrite (global _ _ Next) in R. injection R as <-. discriminate. }
  split; [exact (rules _ _ _ _ _ _ _ New NoneIssued)|]. split; [exact (local_heap _ _ _ _ _ _ Hi Next New NoneIssued)|].
  split; [exact (apart D _ _ _ _ _ _ Hi New)|]. split; [intros; exact (away _ _ _ _ _ _ DH New NoneIssued)|].
  intros b r B R. destruct (New _ _ B R) as [_ [(_ & -> & _)|(_ & -> & _)]]; discriminate.
Qed.
