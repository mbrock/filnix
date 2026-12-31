(** A stopped process supplies bytes, not a promise that future calls
    preserve them. We separate the provider's laws from the checks at
    the entry label and the initial heap obligations. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine Runtime.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine SelectRep SelectTerms
  SelectRuntime SelectFootprint SelectCrossEdge.
From Backend Require BufferBody BufferedOrigin FixedActivation.
From Backend Require Export EntryCore.
From Backend Require Import EntryHeap HeapCheck Frozen Physical EntryPacket EntryFinite CallerRoots.
Import ListNotations.
Local Open Scope Z_scope.

Definition heap_facts w K m v := initial_heap w K m v (ro v).

Definition finite ks m v n a e fs gs :=
  EntryPacket.check (fst ks) m (ro v) v n a e = true /\ layout v = true /\
  forallb fit (m_regions m) = true /\ certificate ks m v fs gs (get_reg S64 RSI v).

Theorem reserve_required w A c : BufferedOrigin.fixed_buffer c = true ->
  FixedActivation.admission w A c -> backed (call_machine c).
Proof.
  intro Fixed. unfold FixedActivation.admission. rewrite Fixed.
  intros (_ & _ & _ & site & xs & (_ & _ & _ & Body & _) & _).
  exact (BufferBody.pages _ _ _ Body).
Qed.
