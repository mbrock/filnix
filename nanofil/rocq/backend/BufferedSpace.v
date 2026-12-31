(** The public packet carries all arguments, including those that the private body reads from the stack.
    The public loan therefore needs no overflow argument area above the return address. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Semantics.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64File Amd64AuditCompiler SelectRuntime SelectRep SelectCrossProtect SelectTerms.
From Backend Require BufferedOrigin PacketRoot PacketTransfer.
From Backend Require FixedActivation FixedSender BufferedBase BufferedCut.
Local Open Scope Z_scope.
Definition facts w md c how := FixedSender.ready w md c how /\ stack_space w (BufferedOrigin.lender c) /\ overflow_backed w (BufferedOrigin.lender c).
Lemma space w c : BufferedOrigin.buffered c = true -> PacketRoot.stack_space w c -> stack_space w (BufferedOrigin.lender c).
Proof.
  intros B S. unfold BufferedOrigin.lender. rewrite B. intros v m M K ro arr Heap Auth x X. apply (S v m M K ro arr Heap Auth x).
  change (limit (call_machine c) - stack_slack <= x < stack (call_machine c) + 8 + 8*0) in X.
  unfold PacketRoot.stack_end. destruct (PacketRoot.adapter c); lia.
Qed.
Lemma overflow w c : BufferedOrigin.buffered c = true -> overflow_backed w (BufferedOrigin.lender c).
Proof.
  intro B. unfold BufferedOrigin.lender. rewrite B. intros v m M x X.
  change (stack (call_machine c) + 8 <= x < stack (call_machine c) + 8 + 8*0) in X. lia.
Qed.
Lemma current w md os {rt} (a : addresses rt (output_lines os)) how ge sites skip c root l pc v :
  BufferedOrigin.buffered c = true -> PacketRoot.stack_space w c ->
  BufferedBase.current w md os a how ge sites skip c root l pc v ->
  facts w md c how /\ FixedSender.backed c v /\ backed (BufferedOrigin.lender c) v.
Proof.
  intros B S [R _ _ _ _ _ Map _ _ _ _ _ _]. split; [exact (conj R (conj (space _ _ B S) (overflow _ _ B)))|].
  split; [exact Map|]. intros x X. unfold BufferedOrigin.lender. rewrite B. apply Map. now apply BufferedOrigin.lender_loan.
Qed.
