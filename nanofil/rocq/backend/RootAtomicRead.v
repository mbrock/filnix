(** An atomic load must return both words from the same read. The
    public call owns the heap and the adapter lends the helper space
    below its private [[frame]]. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Checks Amd64NativeHeap Amd64PointerCheck Amd64AuditRegisters Amd64AuditTransfer Located
  SelectTerms SelectRep SelectRuntime Amd64Published SelectFootprint SelectRetained SelectScalar SelectShadowKeep.
From Backend Require Import SelectAtomicRead.
From Backend Require PacketTransfer.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Theorem read_pair w md c l u v K ro arrays rt base cap x :
  let m := lc_mem l in let outer := call_machine c in
  honest w rt -> preservation w md c -> retained_on w md c l u K ro arrays ->
  lower_on K m ro u base cap -> access_res m x cap 8 Read 8 = Some ok ->
  mapped v = mapped u -> private_change outer u v -> stack v <= stack outer ->
  reg64_at v RDI = x -> reg64_at v RSI = base ->
  valid_call w atomic_name v -> borrows w (PacketTransfer.physical c) atomic_name v ->
  exists t (more : tracked) arr, call_helper rt atomic_name v = Some t /\ kept_regs v t caller_saved /\
    mapped t = mapped v /\
    (forall y, ~ (limit outer - stack_slack <= y < stack v) -> bytes t y = bytes v y) /\
    reg64_at t RAX = atomic_addr m x /\
    (forall h, K h -> more h) /\ (forall k i, SelectFootprint.handles K k i -> SelectFootprint.handles more k i) /\
    (forall h r, object_region h (m_regions m) = Some r -> r_life r = Live -> more h -> K h) /\
    retained_on w md c l t more ro arr /\ home_lower w more m ro t (reg64_at t RDX) (aux_at m x).
Proof.
  intros m outer H Ready Before Root Pass Map Private High Addr Base Valid Loan.
  destruct (retained_range _ _ _ _ _ _ _ _ 8 _ _ (retained_heap _ _ _ _ _ _ _ _ Before) Root ltac:(lia) Pass)
    as (id & obj & EqId & Kept & Found & Low & End & Cap).
  pose proof (retained_change_by _ _ _ _ _ _ _ _ _ Ready Before Map Private) as State.
  pose proof (retained_heap _ _ _ _ _ _ _ _ State) as Heap.
  assert (Source : lower_on K m ro v (addr id) cap).
  { rewrite Cap. left. left. split; [eapply RegionRoot; exact Found|right; now exists id]. }
  pose proof (atomic_read_ok _ _ H (PacketTransfer.physical c) v K m ro arrays Valid Loan (history_at _ _ _ _ _ _ _ _ State) Heap) as Return.
  cbn zeta in Return. specialize (Return id). rewrite Addr,Base,EqId,<- Cap in Return.
  destruct (Return eq_refl Kept Pass) as (t & Call & Mapped & Bytes & Result).
  rewrite EqId in Low.
  pose proof (pair_value _ m _ _ _ id obj x Heap Kept Found
    (conj Low (conj End (access_aligned _ _ _ _ _ _ Pass)))
    (proj2 (retained_load _ _ _ _ _ _ _ _ 8 _ _ S64 Heap Source ltac:(cbn; lia) Pass))) as Values.
  cbn zeta in Values. rewrite <- Result in Values. cbn [fst snd] in Values. destruct Values as [AX Entry].
  destruct (retain_read _ _ _ _ _ _ _ _ _ _ _ _ State Source Cap Pass (proj1 Entry) (proj2 Entry))
    as (more & arr & Grow & Handles & Old & Heap' & New).
  assert (Change : private_change outer v t).
  { intros y Away. split; [apply Bytes; cbn [PacketTransfer.physical call_machine]; fold outer; lia|now rewrite Mapped]. }
  exists t,more,arr. split; [exact Call|]. split; [exact (partial_ok _ _ H _ atomic_partial _ _ Valid Call)|].
  split; [exact Mapped|]. split; [exact Bytes|]. split.
  - exact AX.
  - split; [exact Grow|]. split; [exact Handles|]. split; [exact Old|]. split.
    + exact (retained_change_by _ _ _ _ _ _ _ _ _ Ready Heap' Mapped Change).
    + eapply home_change; [exact New|reflexivity|auto|auto|auto|exact (private_metadata_by _ _ _ _ _ Ready Change)].
Qed.
