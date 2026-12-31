(** The atomic load calls a helper after the bounds [[check]]. The
    helper needs a path from the public entry, even though the check
    borrows only the physical stack. Both calls start at the same
    label with the same registers and bytes. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Located Gimso SelectTerms SelectRep
  SelectRetained SelectFile SelectRouting SelectRun.
From Backend Require PacketTransfer BufferEntry ProviderLoan.
Section Transfer.
Context {rt code} (a : addresses rt code) (mode : routing a) (E : OpenIR.effect)
  (result : FileCall.exit_contract) (ge : genv) (lo : layout) (c : function_call)
  (cut : nat -> bool) (rep : function_call -> lconfig -> nat -> machine -> Prop).
Let run := run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo cut rep c.
Let local := Policy (fun d p v => call_machine d = call_machine c -> call_label d = call_label c -> reaches mode c p v)
  (leaves (policy_of mode)) (fun _ _ _ _ _ => False) (choice (policy_of mode)).
Lemma extend : extends_here a local.
Proof.
  destruct (SelectRouting.extends mode) as (Start & Label & Step).
  split; [|split].
  - intros d p At M L. rewrite M. apply Start. now rewrite <- L.
  - intros d p u n Path At M L. exact (Label c p u n (Path M L) At).
  - intros d p u op suf args h j v line Path At Stay Go M L.
    exact (Step c p u op suf args h j v (Path M L) At Stay Go).
Qed.
Definition restricted := ImageRun a local (fun _ => False)
  extend (ordinary_here mode) (runtime_here mode).
Let d := PacketTransfer.physical c.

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
  - apply as_tree. eapply local_step; [exact At|now apply ProviderLoan.permission|exact Stay| | |exact Progress].
    + intros h j v Choice Step. destruct (Go h j v Choice Step) as (m & Path & Tail).
      exists m. split; [exact Path|]. apply as_tree. rewrite <- More. exact (IH _ _ _ _ Tail).
    + intros h why v Choice Step. specialize (Halt h why v Choice Step). destruct why as [[j| |]| | | | |]; exact Halt.
  - contradiction.
Qed.
End Transfer.
