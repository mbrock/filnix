(** A [[getter]] borrows its caller's stack while the runtime fills in
    a global object. A variadic adapter passes arguments in a buffer,
    so its loan ends just above the return address. Both kinds of
    caller protect the same roots and cache entries. *)
From Stdlib Require Import ZArith.
From Backend Require Import Amd64Word Amd64Machine Gimso SelectRep SelectRuntime SelectRetained.
From Backend Require ColdOrigin PacketRoot PacketTransfer ImageOrigin.
Local Open Scope Z_scope.

Record facts w md c : Prop := {
  preserve : preservation w md c;
  apart : forall x, private (registered_frame w) x -> ~ lent c x;
  floor : 0 <= limit (call_machine c) - stack_slack;
  data : data_tables w md c
}.

Lemma fixed w md c : ready w md c -> facts w md c.
Proof.
  intro R. constructor; [now apply fixed_preservation| | |exact (initial_data _ _ _ R)].
  - destruct (registered_entry _ _ _ R) as (_ & _ & Away & _). intros x X. exact (proj1 (Away x X)).
  - destruct (initial_call _ _ _ R) as [(_ & spec & u & _ & _ & _ & Init & (_ & _ & _ & Low & _) & _) _].
    now rewrite <- Init in Low.
Qed.

Lemma physical w md c : PacketRoot.Generic.ready w md c -> facts w md (PacketTransfer.physical c).
Proof.
  intro R. pose proof (proj2 (ColdOrigin.source_entry _ _ _) (or_intror R)) as Source.
  destruct (PacketRoot.Generic.initial_call _ _ _ R) as
    (_ & Adapter & _ & _ & _ & _ & _ & _ & _ & _ & _ & args & pl & rc & K & ro & _ & _ & _ & _ & (Low & _) & _).
  constructor.
  - destruct (ColdOrigin.source_preservation _ _ _ Source). constructor; assumption.
  - pose proof (ColdOrigin.private_outside _ _ _ Source) as Away.
    unfold ImageOrigin.lender in Away. now rewrite Adapter in Away.
  - exact Low.
  - destruct (PacketRoot.Generic.initial_data _ _ _ R) as [Tables Cache]. split; [exact Tables|].
    intros n g flag Row x Range. destruct (Cache n g flag Row x Range) as [Away Reserved].
    split; [intro Loan; apply Away; now apply (PacketTransfer.physical_loan c x Adapter)|exact Reserved].
Qed.
