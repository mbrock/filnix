(** A caller can receive its arguments in registers or in a packet.
    We recover the stack and thread bounds from the entry it used. *)
From Stdlib Require Import ZArith String Bool.
From Backend Require Import SelectTerms SelectRep SelectRuntime BufferedOrigin Amd64Machine Amd64AuditWorld Amd64Word.
From Backend Require ImageOrigin PacketRoot BufferEntry BufferBody PacketTransfer.
From Backend Require FixedActivation.
Local Open Scope Z_scope.
Definition ready w md o how := FixedActivation.source w md o how /\ match how with
  | ordinary => True | packet _ _ => FixedActivation.fixed_ready w md o how end.
Definition backed o v := forall x, BufferedOrigin.lent o x -> mapped v x = mapped (call_machine o) x.
Lemma cases w md o how : ready w md o how ->
  (ImageOrigin.source w md o /\ BufferedOrigin.lent o = ImageOrigin.lent o) \/
  FixedActivation.fixed_ready w md o how.
Proof.
  destruct how; [|intros [_ R]; now right]. intros [S _]. unfold FixedActivation.source in S.
  destruct (FixedActivation.fixed_buffer o) eqn:F; [now right|]. left. split; [exact S|].
  unfold BufferedOrigin.lent,buffered,ImageOrigin.lent,FixedActivation.fixed_buffer in *.
  destruct (PacketRoot.adapter o) eqn:A.
  - unfold PacketRoot.lent,PacketRoot.stack_end. rewrite A. reflexivity.
  - destruct (BufferEntry.buffer o); [discriminate|reflexivity].
Qed.
Lemma bounds w md o how : let s := call_machine o in FixedActivation.fixed_ready w md o how ->
  stack s + 8 <= size_modulus S64 /\ inline_space o /\ 0 <= limit s - stack_slack /\
  (tls s + 24 <= limit s - stack_slack \/ stack s + 8 <= tls s) /\
  forall x, limit s - stack_slack <= x < stack s + 8 \/ tls s <= x < tls s + 24 ->
    BufferedOrigin.lent o x /\ mapped s x = true.
Proof.
  intros s (_ & site & xs & (_ & _ & Label & Body & _ & _ & _ & Top & _ &
    words & K & ro & fr & _ & _ & (Low & Sep & Map) & _) & _).
  split; [exact Top|]. split; [exact (BufferBody.arrays_at_entry _ _ _ Body)|].
  split; [exact Low|]. split; [exact Sep|]. intros x X. split; [|exact (Map x X)].
  unfold BufferedOrigin.lent,buffered,BufferEntry.buffer. rewrite Label,String.eqb_refl,orb_true_r.
  change (limit s - stack_slack <= x < stack s + 8 + 8*0 \/ tls s <= x < tls s + 24 \/ cc s x).
  rewrite Z.mul_0_r,Z.add_0_r. tauto.
Qed.
From Backend Require ColdOrigin SelectRetained.
Lemma preservation w md o how : ready w md o how -> SelectRetained.preservation w md o.
Proof.
  intro R. destruct (cases _ _ _ _ R) as [[S _]|(_ & site & xs & (_ & _ & _ & _ & P & _) & _)].
  - exact (ColdOrigin.source_preservation _ _ _ S).
  - exact P.
Qed.
