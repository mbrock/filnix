(** The first function can pass an argument on its private stack.
    The IR cannot see that stack, so two machines can agree on all IR
    memory even if only one maps the argument. The old rule required
    both machines to map it. No such call could satisfy that rule. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Plan Layout Amd64Machine SelectTerms SelectRep SelectRuntime SelectContext.
From Backend Require PacketRoot SelectCrossStack.
Local Open Scope Z_scope.
Definition flip s x := mkMachineState (regs s) (flags s) (bytes s) (fun y => if y =? x then negb (mapped s y) else mapped s y) (x87 s) (xmm_bits s).
Theorem conflict w md first c x : ready w md first ->
  limit (call_machine first)-stack_slack <= x < stack (call_machine first) ->
  stack (call_machine c)+8 <= x < PacketRoot.stack_end c -> ~ PacketRoot.overflow_backed w c.
Proof.
  intros R Range X O. set (a := call_machine first).
  assert (Change : private_change a a (flip a x)).
  { intros y Away. split; [reflexivity|]. cbn [flip mapped]. destruct (Z.eqb_spec y x); [|reflexivity].
    subst y. exfalso. apply Away. left. exact Range. }
  pose proof (initial_history _ _ _ R) as H.
  pose proof (O _ _ (proj1 (private_stable _ _ _ R _ _ _ H Change)) x X) as Bad.
  cbn [flip mapped] in Bad. unfold a in Bad. rewrite Z.eqb_refl,(O _ _ H x X) in Bad. destruct (mapped (call_machine c) x); discriminate.
Qed.

(** We can always change the first byte above the return address.
    The first stack argument starts there. *)
Theorem nested w md root F t c : ready w md root -> entered F t c ->
  limit (outer F) = limit (call_machine root) ->
  stack (call_machine c) < stack (outer F) <= stack (call_machine root) ->
  stack (call_machine c) + 8 < PacketRoot.stack_end c -> ~ PacketRoot.overflow_backed w c.
Proof.
  intros R (_ & Low & _ & _ & [ [E _] | Slots ] & Lim & _) Eq Range Nonempty.
  - rewrite E in Range. lia.
  - apply (conflict w md root c (stack (call_machine c)+8) R); [|lia].
    unfold PacketRoot.stack_end in Nonempty. destruct (PacketRoot.adapter c); [lia|].
    unfold inputs,typed_locations in Slots. unfold typed_locations in Nonempty.
    match type of Nonempty with context [bank_locations ?ks ?rs 0 0] =>
      pose proof (SelectCrossStack.bank_span ks rs 0 0) as Span; destruct (bank_locations ks rs 0 0) as [[ls hi] last] end.
    cbn [fst snd] in Slots,Nonempty. specialize (Slots 0 (proj2 (proj2 Span 0) ltac:(lia))). lia.
Qed.
