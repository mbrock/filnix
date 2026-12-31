(** A variadic adapter receives a packet rather than stack arguments.
    A [[getter]] must preserve its caller's roots without claiming any
    of the stack words above the public return address. *)
From Stdlib Require Import ZArith Lia.
From Backend Require Import Amd64Word Amd64Machine Gimso SelectRep SelectRuntime SelectRetained SelectCold.
From Backend Require ImageOrigin PacketRoot PacketTransfer.
Local Open Scope Z_scope.

Lemma source_entry w md c : ImageOrigin.source w md c <-> ready w md c \/ PacketRoot.Generic.ready w md c.
Proof.
  unfold ImageOrigin.source. destruct (PacketRoot.adapter c) eqn:Adapter.
  - split; [now right|]. intros [R|R]; [|exact R].
    destruct (initial_call _ _ _ R) as [[_ (spec & u & _ & _ & _ & _ & _ & Fixed)] _].
    unfold PacketRoot.adapter in Adapter. rewrite Fixed in Adapter. discriminate.
  - split; [now left|]. intros [R|R]; [exact R|].
    destruct (PacketRoot.Generic.initial_call _ _ _ R) as (_ & Bad & _). congruence.
Qed.

(** The helpers must preserve the caller's roots. They cannot borrow
    any byte that the caller registered as private. *)
Definition preservation_and_separation w md c := preservation w md c /\
  forall x, private (registered_frame w) x -> ~ lent (ImageOrigin.lender c) x.

(** The physical loan omits argument words that the adapter never
    received. The helper still preserves all the saved registers and
    the same stack up to and including the public return address. *)
Lemma intact_weaker w c v t : intact w c v t -> intact w (ImageOrigin.lender c) v t.
Proof.
  unfold ImageOrigin.lender. destruct (PacketRoot.adapter c); [|auto].
  assert (Subset : forall x, lent (PacketTransfer.physical c) x -> lent c x).
  { intros x [Stack|Other]; [apply lent_stack|now right].
    change (limit (call_machine c) - stack_slack <= x < stack (call_machine c) + 8 + 8*0) in Stack. lia. }
  intros [Regs Top Limit Links Maps Stack Meta Rows Arrays]. constructor; try assumption.
  - intros x Loan. now apply Maps, Subset.
  - intros x [Loan High]. apply Stack. split; [now apply Subset|exact High].
Qed.

Lemma source_preservation w md c : ImageOrigin.source w md c -> preservation w md c.
Proof.
  rewrite source_entry. intros [R|R]; [now apply fixed_preservation|].
  destruct (PacketRoot.Generic.initial_call _ _ _ R) as
    (_ & Adapter & _ & _ & _ & _ & _ & _ & _ & _ & _ & args & pl & rc & K & ro &
     _ & _ & _ & _ & _ & _ & _ & Frames & _ & _ & Origins & _ & _ & Away & Slots & _).
  constructor; [now exists K|exact Slots| |exact Origins| |exact (PacketRoot.Generic.private_stable _ _ _ R)].
  - intros x X Range. apply (proj1 (Away x X)). unfold PacketRoot.lent, PacketRoot.stack_end.
    rewrite Adapter. unfold reserved in Range. replace (stack (call_machine c) + 8 + 8 * 0) with (stack (call_machine c) + 8) by lia.
    exact Range.
  - intros n g flag Row x Range. exact (proj2 (proj2 (PacketRoot.Generic.initial_data _ _ _ R) n g flag Row x Range)).
Qed.

(** The registration excludes the loan of the public entry. An adapter
    may have a registered byte immediately above the return address. *)
Lemma private_outside w md c : ImageOrigin.source w md c ->
  forall x, private (registered_frame w) x -> ~ lent (ImageOrigin.lender c) x.
Proof.
  unfold ImageOrigin.source. intro R. intros x X Loan. apply ImageOrigin.lender_loan in Loan.
  unfold ImageOrigin.lent in Loan. destruct (PacketRoot.adapter c).
  - destruct (PacketRoot.Generic.initial_call _ _ _ R) as
      (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & args & pl & rc & K & ro &
       _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Away & _).
    exact (proj1 (Away x X) Loan).
  - destruct (registered_entry _ _ _ R) as (_ & _ & Away & _). exact (proj1 (Away x X) Loan).
Qed.
