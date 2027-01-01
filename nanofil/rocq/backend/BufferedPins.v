(** A helper must find the stack pages that the private body borrowed at entry.
    We recover their current mapping from the public loan and separate them from the registered roots. *)
From Backend Require Import Plan Layout.
From Backend Require BufferedAccess BufferedBase BufferedFrame FixedAnchor FixedSender.
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Amd64Word Amd64Machine Amd64Flow Amd64File Amd64AuditCompiler SelectRep SelectRuntime SelectRetained SelectTerms.
From Backend Require BufferedOrigin RootKind PacketRoot SelectHomes PacketTransfer.
Local Open Scope Z_scope.
From Backend Require Import SelectFootprint SelectStack.
From Backend Require ColdOrigin ImageOrigin BufferBody BufferEntry SelectCrossStack.
From Nanofil Require Import Values.
Lemma away_access w md c : BufferedAccess.ready w md c -> forall x, private (registered_frame w) x -> ~ lent (PacketTransfer.physical c) x.
Proof.
  intro R. destruct R as (_ & _ & _ & _ & [G|[Label Body]]).
  - pose proof (ColdOrigin.private_outside _ _ _ (proj2 (ColdOrigin.source_entry w md c) (or_intror G))) as A.
    unfold ImageOrigin.lender in A. rewrite (proj1 (proj2 (PacketRoot.Generic.initial_call _ _ _ G))) in A. exact A.
  - destruct (BufferBody.roots _ _ _ Body) as (K & ro & Apart & _). intros x X Loan. apply (proj1 (Apart x X)), (BufferEntry.buffer_loan _ Label).
    change (limit (call_machine c) - stack_slack <= x < stack (call_machine c) + 8 + 8 * 0 \/ tls (call_machine c) <= x < tls (call_machine c) + 24 \/ cc (call_machine c) x) in Loan.
    now rewrite Z.mul_0_r,Z.add_0_r in Loan.
Qed.
Lemma frozen_at_access w md c : BufferedAccess.ready w md c -> forall i, pins (registered_frame w) i -> frozen (private (registered_frame w)) (call_machine c) (addr i).
Proof.
  intro R. destruct R as (_ & _ & _ & _ & [Ready|[Label Body]]).
  { destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & args & plan & ctx & k & flags & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Pins & _)).
    intros i Pin. exact (proj1 (Pins i Pin)). }
  destruct (BufferBody.roots _ _ _ Body) as (K & ro & _ & _ & _ & _ & Pins & _). intros i Pin. exact (proj1 (Pins i Pin)).
Qed.
Section Loan.
Context (w : world) (md : Syntax.module) (c b : function_call).
Let s := call_machine c.
Let t := call_machine b.
Hypothesis Start : BufferedAccess.setup w md c b.
Lemma subloan_access x : lent b x -> BufferedOrigin.lent c x.
Proof.
  pose proof (proj1 (BufferedAccess.private_root _ _ _ _ Start)) as Low.
  destruct (BufferedAccess.private_root _ _ _ _ Start) as (_ & _ & TLS & Limit & _ & [Eq|Args]); [rewrite Eq in Low;lia|].
  unfold BufferedOrigin.lent. rewrite (proj1 (BufferedAccess.public _ _ _ _ Start)). change (lent b x -> limit s - stack_slack <= x < stack s + 8 + 8*0 \/ tls s <= x < tls s + 24 \/ cc s x).
  unfold lent,typed_locations. cbn zeta. unfold cc. rewrite TLS,Limit.
  unfold inputs,typed_locations in Args.
  match goal with |- context [bank_locations ?ks ?rs 0 0] =>
    pose proof (SelectCrossStack.bank_span ks rs 0 0) as Span; destruct (bank_locations ks rs 0 0) as [[ls hi] last] end.
  cbn [fst snd] in Args |- *. destruct Span as [Size Slots].
  intros [X|X]; [|now right]. left.
  unfold s. destruct (Z.eq_dec hi 0); [lia|]. specialize (Args (hi-1) (proj2 (Slots (hi-1)) ltac:(lia))). lia.
Qed.
Lemma backing_access u : FixedSender.backed c u -> backed b u.
Proof. intros M x X. rewrite M by now apply subloan_access. symmetry. apply (BufferedAccess.loan _ _ _ _ Start),subloan_access,X. Qed.
End Loan.

Definition away w md c R := away_access w md c (BufferedAccess.ordinary _ _ _ R).
Definition frozen_at w md c R := frozen_at_access w md c (BufferedAccess.ordinary _ _ _ R).
Definition subloan w md c b S := subloan_access w md c b (BufferedAccess.prepared _ _ _ _ S).
Definition backing w md c b S := backing_access w md c b (BufferedAccess.prepared _ _ _ _ S).
