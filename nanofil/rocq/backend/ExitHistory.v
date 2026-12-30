(** An IR allocation alone does not tell us where the machine allocator
    found space. At each cut we retain the helper call that supplied
    the address, or the frame bounds that justified a local allocation. *)
From Stdlib Require Import ZArith.
From Nanofil Require Import Memory Semantics.
From Backend Require Import Amd64Word Amd64Machine Amd64Flow SelectRuntime SelectLocalSpace LinkedIR.
From Backend Require SelectAllocate History Ledger.
Local Open Scope Z_scope.

Section Exits.
Variable w : world.
Variable L : links.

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
| returned u ge site xs o t : trace m u -> accepted (E_link L) ge site xs u o t ->
    History.paid w u t -> trace m t.

Lemma account m t : trace m t -> Ledger.account w m t.
Proof.
  induction 1.
  - apply Ledger.start.
  - eapply Ledger.advance; [exact IHtrace|now apply History.same].
  - now apply Ledger.local.
  - eapply Ledger.advance; [exact IHtrace|]. exact (History.grant w rt v t u aligned H0 H1 H2 H3).
  - eapply Ledger.advance; eassumption.
Qed.
End Exits.
