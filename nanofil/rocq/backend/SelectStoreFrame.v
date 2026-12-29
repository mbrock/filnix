(** A scalar store writes the payload of an object. The active frame
    keeps its register and stack values, and the suspended callers
    keep their private words above the current return address. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Located SelectRep SelectReturn SelectStack SelectCall.
Local Open Scope Z_scope.

Lemma saved_position rc s u : rc_framed rc = true -> exit_area rc s u ->
  forall p y, saved rc s p y -> at_slot s (depth rc) <= p <= stack s \/ p = tls s + 16.
Proof.
  intros Linked Area p y Word. pose proof (exit_nonneg _ _ _ Area).
  destruct (exit_link _ _ _ Area Linked) as [Base (d & Thread & Range)].
  unfold saved in Word. rewrite Linked in Word. unfold at_slot in *.
  destruct Word as [[-> _]|[[-> _]|[(e & Slot & -> & _)|[(r & e & Save & -> & _)|Link]]]]; try lia.
  - rewrite Thread in Slot. injection Slot as <-. lia.
  - pose proof (exit_saves _ _ _ Area r e Save). lia.
Qed.

Theorem store_frame md outer cs s v links pm rc st u z a value :
  chain md outer cs s v links -> body pm rc s st v -> rc_framed rc = true -> exit_area rc s u ->
  (forall x, reserved outer x -> x < a \/ a + Z.of_nat (size_bytes z) <= x) ->
  let t := set_bytes (write_at z (bytes v) a value) v in
  chain md outer cs s t links /\ body pm rc s st t.
Proof.
  intros Chain [Homes Frame] Linked Area Away t.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & Thread).
  pose proof (exit_limit _ _ _ Area). pose proof (exit_nonneg _ _ _ Area).
  assert (Clear : forall p, at_slot s (depth rc) <= p <= stack s \/ p = tls s + 16 ->
    p+8 <= a \/ a + Z.of_nat (size_bytes z) <= p).
  { intros p Range. destruct (Z_le_dec (p+8) a); [auto|].
    destruct (Z_le_dec a p); [specialize (Away p ltac:(unfold reserved,stack_slack; lia)); lia|].
    specialize (Away a ltac:(unfold reserved,stack_slack; lia)). destruct z; cbn in Away; lia. }
  split.
  - eapply chain_above; [exact Chain|]. intros p Range. apply write_bytes_outside.
    apply Away. unfold reserved,stack_slack,at_slot in *. lia.
  - constructor.
    + intros n k h Member Here. specialize (Homes _ _ _ Member Here).
      destruct h as [r|d|]; [exact Homes| |exact I].
      destruct Homes as (Kind & Range & Align & Old). split; [exact Kind|].
      split; [exact Range|]. split; [exact Align|]. unfold contents,t. cbn [set_bytes bytes].
      rewrite read_write_at_apart; [exact Old|]. apply Clear. unfold at_slot. lia.
    + apply frame_store; [exact Frame|]. intros p y Word. apply Clear. eapply saved_position; eassumption.
Qed.
