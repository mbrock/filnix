(** A library call can allocate an object and give the caller a pointer
    to it. We show that every pointer the call returns or stores still
    names an existing object whenever it carries an object [[capability]].
    The proof also excludes pointers to the caller's stack objects. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics Identity ExternalCalls ExternalMachine.
From Backend Require Import SelectTerms OpenIR SelectLocalFrame SelectRuntime.
From Backend Require Import InitialCaps.
Import ListNotations.
Local Open Scope Z_scope.

Lemma transport m t allowed c : persists m t -> registered_cap m allowed c -> registered_cap t allowed c.
Proof.
  intros P. destruct c; simpl; auto; intros (r & At & Kind);
    destruct (P _ _ At) as [Same|Dead].
  all: eexists; split; [eassumption|exact Kind].
Qed.

Lemma grew m bs t : grows m bs t ->
  (forall a, ordinary m (m_aux m a)) -> persists m t /\ (forall a, ordinary t (m_aux t a)) /\
  forall b, In b bs -> ordinary t (Obj b) /\ ordinary t (Ro b).
Proof.
  intro H. induction H as [m|m al size b bs t q Size Fresh Bound Grow IH]; intro Aux.
  - split; [apply persists_refl|]. split; [assumption|intros i []].
  - assert (A : forall a, ordinary (allocated m q b) (m_aux (allocated m q b) a)).
    { intro a. cbn [allocated m_aux]. destruct (_ && _)%bool; [exact I|].
      eapply transport; [apply allocated_persists|apply Aux]. }
    destruct (IH A) as (P & T & More). split; [eapply persists_trans; [apply allocated_persists|exact P]|].
    split; [exact T|]. intros i [<-|I]; [|auto]. split; eapply transport; [exact P| |exact P|].
    all: unfold registered_cap; eexists; split; [cbn [allocated m_regions object_region r_id]; rewrite oid_eqb_refl; reflexivity|discriminate].
Qed.

Lemma available src bs m t c : (forall a, ordinary m (m_aux m a)) -> persists m t ->
  (forall s, In s src -> ordinary t (ptr_cap (span_ptr s))) ->
  (forall b, In b bs -> ordinary t (Obj b) /\ ordinary t (Ro b)) ->
  available_cap src bs m c -> ordinary t c.
Proof.
  intros A P S B [->|[(s & I & ->)|[(s & a & _ & _ & _ & _ & ->)|(b & I & [-> | ->])]]].
  - exact Logic.I.
  - auto.
  - eapply transport; [exact P|apply A].
  - exact (proj1 (B b I)).
  - exact (proj2 (B b I)).
Qed.

Theorem returned_sources ge site xs m o t : sources_ok ge xs m -> E_safe ge site xs m o t ->
  exists ys, result_packet (site_result site) o ys /\ sources_ok ge ys t.
Proof.
  intros Good (bs & u & src & wr & rel & ys & Grow & Offered & _ & Local & _ & Packet & Results).
  destruct (grew _ _ _ Grow (proj1 (proj2 Good))) as (P & Aux & Born).
  pose proof (kept_ids_persists _ _ (local_effect_kept _ _ _ _ _ _ Local) (proj1 Local)) as Q.
  assert (Src : forall s, In s src -> ordinary u (ptr_cap (span_ptr s))).
  { intros s I. eapply transport; [exact P|]. eapply offered_ordinary; [exact Good|]. apply Offered, in_or_app; auto. }
  exists ys. split; [exact Packet|]. split.
  - intros p I. eapply transport; [exact (persists_trans _ _ _ P Q)|now apply (proj1 Good)].
  - split.
    + intro a. eapply transport; [exact Q|]. destruct (proj2 (proj2 (proj2 Local)) a) as [->|H]; [apply Aux|].
      exact (available _ _ _ _ _ Aux (persists_refl u) Src Born H).
    + intros p I. eapply transport; [exact Q|]. rewrite Forall_forall in Results.
      exact (available _ _ _ _ _ (proj1 (proj2 Good)) P Src Born (Results _ I)).
Qed.

(** A saved caller may hold the only pointer to an object. We must
    preserve its region even when the arguments and result omit it. *)
Definition keeps_sources (E : effect) := forall ge s xs m o t, E ge s xs m o t -> sources_ok ge xs m ->
  persists m t /\ exists ys, result_packet (site_result s) o ys /\ sources_ok ge ys t.

Theorem safe_keeps : keeps_sources OpenIR.E_safe.
Proof.
  intros ge s xs m o t Effect S. split; [|exact (returned_sources _ _ _ _ _ _ S Effect)].
  destruct Effect as (bs & u & src & wr & rel & zs & Grow & _ & _ & Local & _).
  eapply persists_trans; [exact (proj1 (grew _ _ _ Grow (proj1 (proj2 S))))|].
  exact (kept_ids_persists _ _ (local_effect_kept _ _ _ _ _ _ Local) (proj1 Local)).
Qed.

Definition keeps_canonical (E : effect) := forall ge s xs m o t, E ge s xs m o t -> LocatedMemory.canonical_memory t.

Theorem safe_canonical : keeps_canonical OpenIR.E_safe.
Proof. intros ge s xs m o t (bs & u & src & wr & rel & zs & _ & _ & _ & _ & Bytes & _). exact Bytes. Qed.

(** A [[limit]] can record the identity of a stack object. A library
    that receives this opaque word cannot turn the identity into a
    pointer or copy it into an auxiliary slot. *)
Theorem limit_argument ge site xs m o t b r size :
  object_region b (m_regions m) = Some r -> r_kind r = Stack ->
  sources_ok ge xs m -> E_safe ge site (WLimit (Obj b) size :: xs) m o t ->
  (forall a, m_aux t a <> Obj b /\ m_aux t a <> Ro b) /\
  exists ys, result_packet (site_result site) o ys /\
    forall p, In (WPtr p) ys -> ptr_cap p <> Obj b /\ ptr_cap p <> Ro b.
Proof.
  intros At Kind (G & A & Args) Effect.
  assert (S : sources_ok ge (WLimit (Obj b) size :: xs) m).
  { split; [exact G|]. split; [exact A|]. intros p [Bad|X]; [discriminate|auto]. }
  destruct (safe_keeps _ _ _ _ _ _ Effect S) as (Later & ys & Packet & _ & Aux & Words).
  assert (No : forall c, InitialCaps.ordinary t c -> c <> Obj b /\ c <> Ro b).
  { intros c Good. split; intro Eq; subst c; destruct Good as (s & Found & NotStack);
      destruct (Later _ _ At) as [Same|Dead].
    all: first [rewrite Same in Found|rewrite Dead in Found]; injection Found as <-; exact (NotStack Kind). }
  split; [intro a; apply No, Aux|]. exists ys. split; [exact Packet|]. intros p X. now apply No, Words.
Qed.
