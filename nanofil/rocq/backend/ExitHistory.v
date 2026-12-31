(** An IR allocation alone does not tell us where the machine allocator
    found space. At each cut we retain the helper call that supplied
    the address, or the frame bounds that justified a local allocation.
    When an adapter copies variadic arguments, we record the fresh
    address and show that the copy leaves room for the caller's locals. *)
From Stdlib Require Import ZArith.
From Nanofil Require Import Values Memory Semantics Runtime Identity.
From Backend Require Import Amd64Word Amd64Machine Amd64Flow SelectRuntime SelectLocalSpace LinkedIR.
From Backend Require SelectAllocate SelectBank SelectReserved SelectVariadicStep History Ledger.
Local Open Scope Z_scope.

Section Exits.
Variable w : world.
Variable E : OpenIR.effect.

(** A nested return must both satisfy the linked call and give back
    the space it borrowed. Both facts refer to the same memory. *)
Inductive trace (m : Memory.mem) : Memory.mem -> Prop :=
| begin : trace m m
| same u t : trace m u -> m_regions t = m_regions u -> trace m t
| local u base n : trace m u -> fst (local_space w) <= base < snd (local_space w) ->
    0 <= n -> base+n <= snd (local_space w) -> trace m (allocated u (local_req n) base)
| grant u rt v t (aligned : bool) al :
    let helper := SelectAllocate.allocator aligned in
    trace m u -> honest w rt -> represents_memory w v u -> valid_call w helper v ->
    call_helper rt helper v = Some t ->
    trace m (allocated u (heap_req al (reg64_at v RSI)) (reg64_at t RAX+16))
| freed u x t : trace m u -> free_res x u = Some (ok,t) -> trace m t
| popped u ls t : trace m u -> invalidate_locals ls u = Some t -> trace m t
| returned u ge site xs o t : trace m u -> accepted E ge site xs u o t ->
    History.paid w u t -> trace m t
| copied u xs b : trace m u -> (xs <> nil -> fresh u (SelectVariadicStep.packet_request xs) b) ->
    (stable w -> forall p n, fst (local_space w) <= p -> room (p,snd (local_space w)) u n ->
      room (p,snd (local_space w)) (SelectVariadicStep.promoted u xs b) n) ->
    trace m (SelectVariadicStep.promoted u xs b).

Lemma account m t : trace m t -> Ledger.account w m t.
Proof.
  induction 1.
  - apply Ledger.start.
  - eapply Ledger.advance; [exact IHtrace|now apply History.same].
  - now apply Ledger.local.
  - eapply Ledger.advance; [exact IHtrace|]. exact (History.grant w rt v t u aligned H0 H1 H2 H3).
  - eapply Ledger.advance; [exact IHtrace|]. pose proof (free_res_lifetime _ _ _ _ H0) as Life.
    split; [apply lifetime_ids_persists; [exact Life|]|intros c ls _ Bank; exact (SelectBank.free_spare _ _ _ _ _ Bank Life)].
    intros b r At. pose proof (free_res_keeps_ids _ _ _ _ H0 b ltac:(congruence)).
    destruct (object_region b (m_regions t)); [eauto|contradiction].
  - eapply Ledger.advance; [exact IHtrace|]. eapply History.finish; [|exact H0].
    split; [apply persists_refl|]. intros c older _ Bank. now apply SelectReserved.extend.
  - eapply Ledger.advance; eassumption.
  - eapply Ledger.advance; [exact IHtrace|]. split.
    + intros d obj F. destruct xs as [|x xs]; [now left|]. unfold SelectVariadicStep.promoted.
      rewrite snapshot_values_regions. exact (allocated_persists _ _ _ _ _ F).
    + intros c ls Rows Bank. exact (SelectReserved.promote_spare w c u ls xs b Rows Bank H0 H1).
Qed.
End Exits.
