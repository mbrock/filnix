(** The collector reads each array slot in a new [[frame]] before the
    callee can fill it. We show that the prologue cleared every slot
    and that each read stays inside the public caller's stack. *)
From Backend Require BufferedBase BufferedSegment BufferedAdvance FixedPublic FixedSender FixedAnchor BufferedFrame BufferedCut BufferedSaved BufferedLet.
From Backend Require BufferedOrigin BufferedAccess.
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Plan Abi Layout Regs Amd64Machine Amd64Word Amd64Memory Amd64Asm
  Amd64Survives Amd64StaticUsesLines Amd64Step Gimso SelectTerms SelectRep SelectRuntime
  SelectMap SelectMapOrigin SelectInstall SelectMapEntry SelectReturn SelectAuxLayout SelectAuxIndex
  SelectAuxRow SelectLocalState SelectLocalInit.
Local Open Scope Z_scope.
From Backend Require PacketRoot.
From Backend Require Import SelectAuxEntry.

Lemma stack_array_word_access w md c v q : let s := call_machine c in BufferedAccess.ready w md c ->
  (tls s+24 <= limit s-stack_slack \/ stack s+8 <= tls s) ->
  limit s-stack_slack <= q -> q+8 <= stack s -> 0 <= q -> q mod 8 = 0 -> accessible S64 q v = true ->
  aux_readable v q /\ aux_apart (tls s) q /\ forall x, q <= x < q+8 -> reserved s x \/ outer_word s x.
Proof.
  intros s Ready Sep Low High Pos Align Read. pose proof (get_reg_range S64 RSP s) as Bound.
  change (0 <= stack s < 2^64) in Bound. split.
  { split; [exact Pos|]. split; [exact (Z.le_trans _ _ _ High (Z.lt_le_incl _ _ (proj2 Bound)))|now split]. }
  split; [split; [lia|]|intros; left; left; lia].
  intros x X Buffer. apply (proj2 (proj2 (proj1 (proj2 (proj2 (proj2 (proj2 (BufferedAccess.limits _ _ _ Ready)))))) x Buffer)). fold s. lia.
Qed.
Definition stack_array_word w md c v q ready := stack_array_word_access w md c v q (BufferedAccess.ordinary _ _ _ ready).
