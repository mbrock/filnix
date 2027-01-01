(** Before a [[poll]], the machine loads the thread pointer and the
    current [[origin]] into argument registers. We use that state to
    identify the objects the collector must keep. The thread test may
    leave flags undefined, but no root depends on those flags. *)
From Backend Require BufferedAccess BufferedBase FixedSender BufferedScan BufferedPins.
From Backend Require BufferedOrigin.

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64StaticUsesLines Located LocatedAllocation LocatedNeed Gimso SelectRep SelectStack SelectReturn
  SelectRetained SelectRuntime SelectRuntimePoll SelectPoll SelectCollect.
From Backend Require SelectPollFrame SelectSuspended.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require Import SelectPollRoots.
From Backend Require Import Amd64AuditWorld.
From Backend Require RootSaved PacketRoot RootScan ProviderRoot ColdOrigin BufferEntry.
Lemma flags_access w md c inner pm rc s st u m :
  let outer := call_machine c in let thread := tls outer in
  BufferedAccess.setup w md c inner -> FixedSender.backed c u -> SelectPollFrame.check pm rc = true -> exit_area rc s u ->
  body pm rc s st u -> stack s <= stack outer -> limit s = limit outer -> tls s = thread ->
  exists d, let a := effective_address (mkAddress RBP (-d)) u in
    slot (rc_cx rc) KThread = Some d /\ fits_signed S32 (-d) = true /\
    fits_signed S32 (eight - cx_base (rc_cx rc)) = true /\
    BufferEntry.owned c m u a 8 Read /\ accessible S64 a u = true /\ word_at u a = thread /\
    thread + thread_state < size_modulus S64 /\ accessible S8 (thread + thread_state) u = true.
Proof.
  intros outer thread Ready Map Test Area [_ [BP [_ [_ [_ Saved]]]]] High Limit Thread.
  unfold SelectPollFrame.check in Test. rewrite !andb_true_iff in Test. destruct Test as [[[[[[Framed _] _] Fits] Slot] _] _].
  destruct (exit_link _ _ _ Area Framed) as [_ [d [At Bound]]]. rewrite At in Slot.
  apply andb_true_iff in Slot as [Disp _]. exists d. cbn zeta.
  assert (Addr : effective_address (mkAddress RBP (-d)) u = at_slot s d).
  { unfold effective_address. cbn [address_base address_displacement]. pose proof (get_reg_range S64 RBP u).
    pose proof (exit_low _ _ _ Area). rewrite BP,wrap_small; unfold at_slot in *; lia. }
  rewrite Addr. split; [exact At|]. split; [exact Disp|]. split; [exact Fits|].
  pose proof (exit_limit _ _ _ Area) as Low. rewrite Limit in Low. fold outer in Low.
  split; [left; fold outer; unfold stack_slack; unfold at_slot in *; intuition lia|].
  split; [apply (exit_map _ _ _ Area); left; unfold at_slot; lia|].
  split; [apply Saved; right; right; left; exists d; auto|].
  split; [pose proof (exit_thread _ _ _ Area); unfold thread_state; lia|].
  apply all_mapped_spec. intros i I. change (0 <= i < 1) in I. unfold thread_state.
  rewrite Map by (unfold BufferedOrigin.lent; rewrite (proj1 (BufferedAccess.public _ _ _ _ Ready)); right; left; cbn [PacketTransfer.physical call_machine]; fold outer thread; lia).
  destruct (BufferedAccess.limits _ _ _ (BufferedAccess.public _ _ _ _ Ready)) as (_ & _ & Pages & _).
  apply Pages. right. fold outer thread. lia.
Qed.

Definition flags w md c inner pm rc s st u m S :=
  flags_access w md c inner pm rc s st u m (BufferedAccess.prepared _ _ _ _ S).
