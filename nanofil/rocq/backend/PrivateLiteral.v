(** A library may return a pointer into a static message even when the
    caller never passed that pointer. Every file shares the same memory
    relation, so one law covers the entry and each library reply. *)
From Stdlib Require Import List.
From Nanofil Require Import Values Memory.
From Backend Require Import Asm Amd64Word Amd64Machine Amd64Checks SelectTerms SelectRuntime SelectFootprint.
From Backend Require PrivateHeap SelectContext.
Import ListNotations.

Definition literal v m b r := object_region b (m_regions m) = Some r /\
  r_kind r = GlobalData /\ r_life r = Live /\
  header_at (set_reg S64 RCX (addr b) v) (addr b) r true.

(** A provider can prove this fact about its own world even before the
    caller holds the pointer. The safety theorem requires only registration. *)
Definition checked extra w first := PrivateHeap.registered extra (call_memory first) /\
  forall p b, In p extra -> ptr_cap p = Ro b -> exists r,
    literal (call_machine first) (call_memory first) b r /\
    forall v m, represents_memory w v m -> literal v m b r.

Lemma delivery extra w first base m v K ro arrays p b : checked extra w first ->
  In p extra -> ptr_cap p = Ro b -> SelectContext.retained w base m v K ro arrays ->
  exists r, literal (call_machine first) (call_memory first) b r /\ literal v m b r /\
    (K b -> ro b = true).
Proof.
  intros [_ Law] Member Cap Reply. destruct (Law p b Member Cap) as (r & Entry & Stable).
  pose proof (Stable v m (SelectContext.history _ _ _ _ _ _ _ Reply)) as Now.
  exists r. split; [exact Entry|]. split; [exact Now|]. intro Kept.
  pose proof (SelectContext.storage _ _ _ _ _ _ _ Reply v eq_refl ltac:(intros;now split)) as Heap.
  destruct Now as (At & _ & _ & Header).
  rewrite <- (readonly_flag _ _ _ _ (headers_on _ _ _ _ _ Heap b r Kept At)).
  exact (readonly_flag _ _ _ _ Header).
Qed.

Lemma heap_only extra m : (forall p, In p extra -> exists b, ptr_cap p = Obj b) ->
  (PrivateHeap.registered extra m <-> forall p, In p extra -> exists b r,
    ptr_cap p = Obj b /\ object_region b (m_regions m) = Some r /\ r_kind r = Heap).
Proof.
  intro Only. split.
  - intros R p I. destruct (R p I) as (b & r & At & [[Cap Kind]|[Cap Kind]]).
    + exists b,r. auto.
    + destruct (Only p I) as [d D]. congruence.
  - intros R p I. destruct (R p I) as (b & r & Cap & At & Kind). exists b,r. auto.
Qed.
