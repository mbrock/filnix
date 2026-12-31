(** The adapter uses a [[snapshot]] instead of incoming stack words.
    We check its local path with no incoming arguments, then give the
    body the original image policy at the destination. *)
From Backend Require BufferEntry.
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Located Gimso SelectTerms SelectRep
  SelectRetained SelectFile SelectRouting SelectRun.
From Backend Require PacketRoot PacketTransfer ColdOrigin.
Local Open Scope Z_scope.

Lemma physical w md c : PacketRoot.Generic.ready w md c ->
  preservation w md (PacketTransfer.physical c) /\
  forall t p, backed (PacketTransfer.physical c) t -> limit (call_machine c) - stack_slack <= p ->
    p <= stack (call_machine c) -> accessible S64 p t = true.
Proof.
  intro R. split.
  - assert (H : preservation w md c) by (apply ColdOrigin.source_preservation,ColdOrigin.source_entry; now right).
    destruct H. constructor; assumption.
  - intros t p Map Low High. apply all_mapped_spec. intros i I. change (0 <= i < 8) in I.
    rewrite Map by (apply SelectRetained.lent_stack; cbn [PacketTransfer.physical call_machine]; lia).
    destruct (PacketRoot.Generic.initial_call _ _ _ R) as
      (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & args & pl & rc & K & ro & _ & _ & _ & _ & (_ & _ & Pages) & _).
    apply Pages. left. change (limit (call_machine c) - stack_slack <= p+i < stack (call_machine c)+8). lia.
Qed.

Lemma retained w md c l v K ro arrays : retained_on w md c l v K ro arrays ->
  retained_on w md (PacketTransfer.physical c) l v K ro arrays.
Proof.
  intros [A B C D E F G H I J]. constructor; try assumption. destruct I. constructor; assumption.
Qed.

Section Transfer.
Context {rt code} (a : addresses rt code) (mode : routing a) (E : OpenIR.effect)
  (result : FileCall.exit_contract) (ge : genv) (lo : layout) (c : function_call)
  (cut : nat -> bool) (rep : function_call -> lconfig -> nat -> machine -> Prop).
Let run := run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo cut rep c.
Let local := Policy (fun _ _ _ => True) (leaves (policy_of mode)) (fun _ _ _ _ _ => False) (choice (policy_of mode)).
Definition restricted := ImageRun a local (fun _ => False)
  ltac:(repeat split; intros; exact I) (ordinary_here mode) (runtime_here mode).
Let d := PacketTransfer.physical c.
Lemma permission l u line : line_permission FileCall.owned a ge lo d l u line ->
  line_permission BufferEntry.owned a ge lo c l u line.
Proof.
  intros [(o & Decode & Permit)|(m & Step & o & Decode & Permit)];
    [left|right; exists m; split; [exact Step|]]; exists o; split; [exact Decode| |exact Decode|].
  all: intros p n r Touch; destruct (Permit p n r Touch) as [[S|[T|[(_ & i & Bad & _)|Rest]]]|Other];
    [left; now left|left; right; now left|contradiction|left; right; right; now right|now right].
Qed.

Definition next (_ : function_call) l j v := run (cut j) l j v.
Lemma transfer last : (forall j, last j = false -> cut j = false) ->
  forall stop l pc u, run_by restricted (OutsideStep:=E) FileCall.owned (fun _ => result c) ge lo last next d stop l pc u ->
  run (if stop then cut pc else false) l pc u.
Proof.
  intro Off. unfold run_by at 1. cbn beta iota zeta.
  fix IH 5. intros stop l pc u T.
  assert (More : forall j, (if last j then cut j else false) = cut j) by
    (intro j; destruct (last j) eqn:H; [reflexivity|symmetry; now apply Off]).
  destruct T as [l pc u State|l m pc u name At Path Tail|l pc u op suf args x At Permit Stay Go Halt Progress|
    l pc u op suf args accept x At Permit Away Ask Resume].
  - exact State.
  - eapply routed_label; [exact At|exact Path|]. rewrite <- More. exact (IH _ _ _ _ Tail).
  - apply as_tree. eapply local_step; [exact At|now apply permission|exact Stay| | |exact Progress].
    + intros h j v Choice Step. destruct (Go h j v Choice Step) as (m & Path & Tail).
      exists m. split; [exact Path|]. apply as_tree. rewrite <- More. exact (IH _ _ _ _ Tail).
    + intros h why v Choice Step. specialize (Halt h why v Choice Step). destruct why as [[j| |]| | | | |]; exact Halt.
  - contradiction.
Qed.
End Transfer.
Print Assumptions transfer.
