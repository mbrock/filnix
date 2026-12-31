(** A library can use private [[root|roots]] without receiving them in its
    argument registers. We put their pointers in a proof-only list so that
    the existing effect lemmas can follow the same capabilities. The call
    site, converted arguments and result still have their original types. *)
From Stdlib Require Import List.
From Nanofil Require Import Values Memory Runtime Semantics Identity ExternalCalls ExternalMachine.
From Backend Require Import OpenIR InitialCaps InitialStep SelectTerms.
Import ListNotations.

Lemma offer extra xs gs m c : supplied xs (extra ++ gs) m c ->
  supplied (map WPtr extra ++ xs) gs m c.
Proof.
  induction 1 as [p H|p H|c a H IH R].
  - apply argument_cap,in_or_app. now right.
  - apply in_app_iff in H as [InRoot|Global].
    + apply argument_cap,in_or_app. left. now apply in_map.
    + now apply global_cap.
  - now apply loaded_cap with c.
Qed.

Lemma effect_arguments extra ge site xs m o t : E_roots extra ge site xs m o t ->
  E_safe ge site (map WPtr extra ++ xs) m o t.
Proof.
  intros (born & u & src & wr & rel & ys & Grow & Offered & Releases & Rest).
  exists born,u,src,wr,rel,ys. split; [exact Grow|]. split.
  - intros s InS. apply offer. now apply Offered.
  - split; [|exact Rest]. intros b InB. destruct (Releases b InB) as [Ptr Region].
    split; [now apply offer|exact Region].
Qed.

(** Registration records an object's identity and kind. It does not say
    whether the object is still live. An [Ro] root grants the library
    exactly what passing that pointer as an argument would grant. The
    effect follows loads, so a read-only table of message pointers gives
    the library every [[capability]] it can load from the table, including
    any writable ones. *)
Definition registered extra m := forall p, In p extra -> exists b region,
  object_region b (m_regions m) = Some region /\
  ((ptr_cap p = Obj b /\ r_kind region = Heap) \/
   (ptr_cap p = Ro b /\ r_kind region = GlobalData)).

Lemma retained extra m t : persists m t -> registered extra m -> registered extra t.
Proof.
  intros P Roots p H. destruct (Roots p H) as (b & r & At & Kind).
  exists b. destruct (P _ _ At) as [Same|Dead]; eexists; split; [eassumption|exact Kind|eassumption|exact Kind].
Qed.

Lemma sources extra ge xs m : registered extra m -> sources_ok ge xs m ->
  sources_ok ge (map WPtr extra ++ xs) m.
Proof.
  intros Roots (G & A & X). split; [exact G|]. split; [exact A|].
  intros p H. apply in_app_iff in H as [R|Arg]; [|now apply X].
  apply in_map_iff in R as (q & E & I). injection E as ->.
  destruct (Roots p I) as (b & r & At & [[Cap Kind]|[Cap Kind]]); rewrite Cap;
    exists r; split; [exact At|congruence|exact At|congruence].
Qed.

Theorem preserve extra ge site xs m o t : E_roots extra ge site xs m o t ->
  registered extra m -> sources_ok ge xs m ->
  registered extra t /\ persists m t /\ exists ys, result_packet (site_result site) o ys /\ sources_ok ge ys t.
Proof.
  intros E R S. pose proof (safe_keeps _ _ _ _ _ _ (effect_arguments _ _ _ _ _ _ _ E)
    (sources _ _ _ _ R S)) as H. split; [exact (retained _ _ _ (proj1 H) R)|exact H].
Qed.
