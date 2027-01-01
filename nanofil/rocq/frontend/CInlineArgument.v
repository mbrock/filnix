(** A call argument need not be a copy or a store. Inlining copies
    that argument into the callee's parameter. This IR example shows
    why checking only copies and stores before optimization would not
    suffice. It makes no claim that C lowering emits such an argument. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Syntax IRNotation.
From Backend Require Import GetterSource.
From Backend Require Nfb.
From Opt Require Import Opt.
From Frontend Require Import CKeys COptFunctions COptKeys CGetterInput.
Import ListNotations.
Local Open Scope string_scope.

Definition example (n : term) := Nfb.enc_module [
  IFunc ir_fn{ "local" "sink"(P %"p") -> RVoid {
    @"start": => ret void
  } };
  IFunc ir_fn{ "export" "run"() -> RVoid {
    @"start": call void $"sink" (P val(Global n)) => ret void
  } }].

Lemma before n : source atom (needed false) (example n).
Proof.
  cbn [source example Nfb.enc_module Nfb.enc_item Nfb.enc_func Nfb.enc_block
    fn_blocks fn_name b_insts map entry in_block].
  repeat first [solve [apply (instruction_spec false); reflexivity] | constructor].
Qed.

Example after :
  option_map (residual true) (optimize OptO1Small (example (TInt 7))) = Some false /\
  option_map (residual true) (optimize OptO1Small (example (TAtom "7"))) = Some true.
Proof. vm_compute. now split. Qed.

Theorem counterexample : exists src dst,
  named src /\ source atom (needed false) src /\ optimize OptO1Small src = Some dst /\
  ~ source atom (needed true) dst.
Proof.
  pose proof (proj1 after) as A.
  destruct (optimize _ _) as [dst|] eqn:E; [|discriminate].
  assert (K : named (example (TInt 7))) by repeat constructor.
  exists (example (TInt 7)),dst. split; [exact K|]. split; [apply before|]. split; [exact E|].
  intro S. apply (residual_spec _ _ (optimize_keys _ _ _ K E)) in S.
  cbn [option_map] in A. rewrite S in A. discriminate.
Qed.
