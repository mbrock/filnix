(** The public and private calls share a stack limit and a thread.
    Private writes stay inside the public loan, and the private body cannot spend more than the public call reserved. *)
From Backend Require BufferedBase BufferedFrame FixedAnchor FixedSender.
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Amd64Word Amd64Machine Amd64Flow Amd64File Amd64AuditCompiler SelectRep SelectRuntime SelectRetained SelectTerms.
From Backend Require BufferedOrigin RootKind PacketRoot SelectHomes PacketTransfer.
Local Open Scope Z_scope.
Lemma private c b u v : BufferedBase.root c b -> private_change (call_machine b) u v -> private_change (call_machine c) u v.
Proof.
  intros (Low & _ & TLS & Limit & _) Change x Away. apply Change. unfold cc. rewrite TLS,Limit. unfold cc in Away. intuition lia.
Qed.
Lemma credit w md os {rt} (a : addresses rt (output_lines os)) how c b u :
  BufferedBase.anchor w md os a how c b u -> local_credit b <= local_credit c.
Proof.
  intro A. pose proof (BufferedFrame.shape _ _ _ _ _ _ _ _ A) as (Below & _ & _ & Lim & _).
  assert (Eq : local_objects (call_function b) = local_objects (call_function c)).
  { unfold BufferedBase.anchor,BufferedFrame.anchor,RootKind.anchor in A. destruct (PacketRoot.adapter c).
    - destruct A as (pl & i & pc & _ & _ & _ & Call & _). rewrite Call. reflexivity.
    - destruct A as [(_ & (tag & need & words & res & pc & _ & Call & _) & _) _]. rewrite Call. reflexivity. }
  unfold local_credit. rewrite Eq,Lim. lia.
Qed.
