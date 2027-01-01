(** A service can change the heap while its caller has live stack
    objects. We use the same memory contract as a named library return
    and keep the caller's stack records through each nested crossing. *)
From Stdlib Require Import List ZArith.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics Machine Steps ExternalMachine.
From Backend Require Import OpenIR LinkedIR LinkedRows.
From Backend Require Import ServiceLink.
Import ListNotations.

Section Rows.
Variable extra : list Values.ptr.
Variable svc : OpaqueService.service.

(** The universal bound depends only on the result binding. We reuse the
    enclosing call's fields to instantiate it. The service neither looks
    up that name nor claims that it implements the enclosing function. *)
Lemma path_book (outer : call_site) R ge m log c d : preserves (forget R) ->
  ge_free ge = free_res -> LocatedMemory.canonical_environment ge ->
  path extra svc R ge log c d -> LocatedMemory.canonical_memory (c_mem c) /\ book m (c_mem c) (frames c) ->
  LocatedMemory.canonical_memory (c_mem d) /\ book m (c_mem d) (frames d).
Proof.
  intros Sub Free Env Run. induction Run as [log c d Step|c|]; auto.
  intros [Bytes B]. destruct Step as [a b Move|a s xs o t e log Site Args Eff Bind|a x e Return].
  - split; [eapply LocatedMemory.memory_step|eapply core_book]; eassumption.
  - destruct (Sub _ _ _ _ _ _ (ex_intro _ log Eff) Bytes (empty_rows _ _ _ B)) as [After Q].
    exact (conj After (append_book _ _ _ _ B Q)).
  - destruct Return as (_ & _ & _ & Bound & _).
    pose (s := mkCallSite (site_label outer) (OpaqueService.dest x) (site_name outer)
      (site_args outer) (site_rest outer) (site_jump outer)).
    destruct (leaves_roots extra _ _ _ _ _ _ (Bound s eq_refl) Bytes (empty_rows _ _ _ B)) as [After Q].
    exact (conj After (append_book _ _ _ _ B Q)).
Qed.

Theorem nested L n : environments L -> preserves (forget (depth extra svc L n)).
Proof.
  intro Links. induction n; intros ge s xs m o t [log Eff] Bytes Empty.
  - exact (leaves_roots extra ge s xs m o t (proj2 (proj2 Eff)) Bytes Empty).
  - cbn [depth] in Eff. unfold ServiceLink.extend in Eff.
    destruct (L ge (site_name s)) as [[dst f]|] eqn:Found; [|exact (leaves_roots extra _ _ _ _ _ _ (proj2 Eff) Bytes Empty)].
    destruct (Links _ _ _ _ Found) as [Free Env].
    destruct Eff as (_ & _ & ys & words & fr & fuel & ir & raw & _ & Frame & _ & Run & Stack & _ & Clean & _).
    assert (B : book m m [fr_locals fr]).
    { eapply (enter_book m m [] f (ys,xs) fr); [apply begin_book; [exact Empty|intros b (? & [] & _)]|exact Frame]. }
    destruct (path_book s _ _ m _ _ _ IHn Free Env Run (conj Bytes B)) as [Last Q].
    unfold frames in Q. rewrite Stack in Q. split.
    + exact (LocatedMemory.invalidate_memory _ _ _ Last Clean).
    + exact (leave_book _ _ _ _ _ Q Clean).
Qed.

Theorem linked_boundary L log ge s xs m o t : environments L -> linked extra svc L log ge s xs m o t ->
  LocatedMemory.canonical_memory m -> freed_empty (m_regions m) -> objects_fit (m_regions t) ->
  (exists ys, result_packet (site_result s) o ys) -> boundary s m o t.
Proof.
  intros Env [n Eff] Bytes Empty Fit Packet.
  destruct (nested L n Env _ _ _ _ _ _ (ex_intro _ log Eff) Bytes Empty) as [B Q].
  constructor; [assumption|assumption|exact (conj Fit (empty_rows _ _ _ Q))|exact (kept_ids _ _ _ Q)|now apply close_book].
Qed.
End Rows.
