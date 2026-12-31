(** A call can enter a private body and later return to the adapter.
    We show that the public call owns the storage used by each machine
    instruction up to the next cut. *)

From Stdlib Require Import List ZArith Relations Lia.
From Nanofil Require Import Syntax Semantics.
From Backend Require Import Asm Amd64Word Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditCompiler Amd64File Amd64LoopGuard Located Gimso SelectRep SelectCall SelectFragment
  SelectFile SelectReturn SelectRouting.
From Backend Require ProviderRoot BufferEntry OpenLocated SelectRun.
Import ListNotations.
Local Open Scope nat_scope.
Section LocalPlacement.
Context {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract}
  {rt code} {a : addresses rt code} (mode : routing a) (c : function_call) (ge : genv) (lo : layout)
  (cut : nat -> bool) (inv : function_call -> lconfig -> nat -> machine -> Prop).
Let run := run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo cut inv c.

Lemma local_leaf l pc u : inv c l pc u -> run true l pc u.
Proof. intro State. apply as_tree, SelectRun.leaf. exact State. Qed.

Context (post : option target -> lconfig -> machine -> Prop) (last : nat) (start : lconfig).

Lemma placed_local
  (exit_at : forall dst l v j, lreachable ge lo start l -> post dst l v -> SelectFragment.destination code last dst j ->
    run (cut j) l j v)
  lines pc l u : stays_on mode lines -> lreachable ge lo start l -> placed_at code pc lines -> pc + List.length lines = last ->
  (forall j, pc < j < last -> cut j = false) -> fragment_with BufferEntry.owned result a c ge lo post lines pc l u ->
  run (match lines with [] => cut pc | _ => false end) l pc u.
Proof.
  intros Local Path Here Size Interior Run.
  refine (placed_by mode BufferEntry.owned result ge lo cut inv c
    (fun dst m v => lreachable ge lo start m /\ post dst m v) last start _ lines pc l u
    (OpenLocated.lift_run _ _ _ _ _ Path) Here Size Interior _).
  - intros dst m v j _ [Steps End]. exact (exit_at dst m v j Steps End).
  - apply SelectRun.local_fragment_lift; [apply Forall_forall; exact Local|].
    clear Local Here Size Interior. revert pc l u Path Run.
    induction lines as [|[[z|n]|x|op suf args|d] tail IH]; intros pc l u Path Run; try contradiction.
    + now split.
    + exact (IH (S pc) l u Path Run).
    + destruct Run as [Access Step]. split; [exact Access|]. intro h. specialize (Step h).
      destruct (file_step a h pc (Ins op suf args) u) as [[[j|why] v]|]; try exact Step.
      destruct Step as (m & Next & [[Same Rest]|(name & Target & End)]); exists m; split; [exact Next| |exact Next|].
      * left. split; [exact Same|]. apply IH; [eapply rt_trans; eassumption|exact Rest].
      * right. exists name. split; [exact Target|]. split; [eapply rt_trans; eassumption|exact End].
Qed.

Lemma segment_local
  (exit_at : forall dst l v j, lreachable ge lo start l -> post dst l v -> SelectFragment.destination code last dst j ->
    cut j = true /\ inv c l j v)
  lines pc l u : stays_on mode lines -> lreachable ge lo start l -> placed_at code pc lines -> pc + List.length lines = last ->
  (forall j, pc < j < last -> cut j = false) -> fragment_with BufferEntry.owned result a c ge lo post lines pc l u ->
  run (match lines with [] => cut pc | _ => false end) l pc u.
Proof.
  apply placed_local. intros dst m v j Path End Target.
  destruct (exit_at dst m v j Path End Target) as [Cut State]. rewrite Cut. now apply local_leaf.
Qed.
End LocalPlacement.
Local Open Scope Z_scope.
Theorem adapter_fragment {result : FileCall.exit_contract} (LocalExit : local_exit result) outer inner {rt code} (a : addresses rt code) ge lo post lines pc l u resume :
  ProviderRoot.root outer inner ->
  line_at a (caller_pc (call_machine inner)) = Some resume ->
  fragment result a inner ge lo post lines pc l u -> fragment_with BufferEntry.owned result a outer ge lo post lines pc l u.
Proof.
  intros Root Local. revert pc l u. induction lines as [|line tail IH]; intros pc l u Run; [exact Run|].
  specialize (IH (S pc)).
  destruct line as [[|name]| |op suf args|]; try contradiction; [now apply IH|].
  destruct Run as [(o & Decode & Access) Step]. split.
  - exists o. split; [exact Decode|]. intros p n need Touch. destruct (Access p n need Touch) as [Own|Cap]; [left|now right].
    exact (ProviderRoot.nested outer inner [] [] inner (call_machine inner) [] _ _ _ _ _ Root (chain_nil _ _ _) (or_introl eq_refl) Own).
  - intro h. specialize (Step h). destruct (file_step a h pc (Ins op suf args) u) as [[[j|why] v]|] eqn:Run; [| |contradiction].
    + destruct Step as (next & Path & [[-> More]|Exit]); exists next; split; try assumption.
      * left. split; [reflexivity|now apply IH].
      * now right.
    + destruct why as [[addr| |]| | | | |]; try exact Step.
      2: { destruct Step as (last & out & Path & Final & Exit & Fail).
           exists last,out. split; [exact Path|]. split; [exact Final|]. split; [exact Exit|].
           exact (proj2 LocalExit inner outer _ _ _ Fail). }
      destruct Step as (last & outcome & _ & _ & _ & ReturnedHere).
      pose proof (proj1 LocalExit _ _ _ _ _ ReturnedHere) as Eq.
      pose proof (returned_outside _ _ _ _ _ _ _ _ Decode Run) as Outside.
      unfold caller_pc in Local. congruence.
Qed.
