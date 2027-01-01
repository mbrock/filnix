(** The simplifier tries rewrites in order. Each successful rewrite
    returns a clean value or clean inputs to the next recursive call.
    Failure leaves the original operation available as a fallback. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Semantics.
From Backend Require Import Text Order Pizlonate Liveness TermCfg Escape Promote Copy GetterSource GetterCopies.
From Opt Require Import OptIr Simplify.
From Frontend Require Import CGlobalTerms CGlobalAddress CGlobalArithmetic CGlobalBoolean.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Local Ltac attempt := let R := fresh in match goal with
  |- simplified_ok (match ?r with _ => _ end) => assert (R : success simplified_ok r); [|destruct r; [exact R|]] end.

Theorem operation fuel k op args classes filc bs defs : booleans bs -> facts defs -> clean op -> Forall clean args ->
  simplified_ok (simplified fuel k op args classes filc bs defs).
Proof.
  intros B [M D]. revert op args. induction fuel as [|fuel IH]; intros op args O A;
    assert (F : simplified_ok (SimpOp op args)) by (now split).
  { exact F. }
  cbn [simplified]. destruct (is_atom "copy" op).
  { destruct args as [|x xs]; [exact F|]. pose proof (Forall_inv A) as X.
    destruct x as [| |g [|v [|]]|], xs; try exact F; try exact X. destruct (String.eqb _ _); [exact F|exact X]. }
  match goal with |- simplified_ok (if ?t then _ else _) => destruct t end.
  { destruct args as [|x [|y [|]]]; try exact F. exact (Forall_inv A). }
  attempt. { branches; cbn [success simplified_ok]; assemble. }
  attempt. { destruct (_ && _); [|exact I]. destruct args as [|x [|y [|]]]; try exact I.
    destruct (_ && _); [|exact I]. apply IH; [exact O|]. unpack. assemble. }
  attempt. { destruct op as [| |f [|c [|ck [|]]]|], args as [|x [|y [|]]]; try exact I.
    destruct (_ && _); [|exact I]. pose proof (mirror c) as C. destruct (mirrored_cond _); [|exact I].
    apply IH; cbn [success] in C; unpack; assemble. }
  attempt. { destruct (is_int_class k); [now apply identity|exact I]. }
  pose proof (cancel k op args defs D) as R. destruct (cancel_arith _ _ _ _) as [[v|o xs]|]; [exact R|apply IH; apply R|].
  attempt. { destruct op as [| |f [|c [|ck [|]]]|]; try exact I. destruct (_ && _); [|exact I].
    pose proof (boolean c ck k _ classes _ _ B M A) as P. destruct (boolean_cmp _ _ _ _ _ _ _); [exact P|].
    pose proof (compare_args c ck args _ D) as Q. destruct (cancel_cmp _ _ _ _); [now apply IH|exact I]. }
  destruct op as [| |f [|t [|]]|], args as [|v [|]]; try exact F. destruct (String.eqb _ _); [|exact F].
  destruct (tmp_name v) as [|b [|]]; try exact F. attempt.
  { destruct (nm_find b bs) eqn:E; [|exact I]. pose proof (same classes k _ (B _ _ E)) as S.
    destruct (same_class_temp _ _ _); [cbn [success simplified_ok tmp] in *; assemble|exact I]. }
  destruct (nm_find b (sd_main defs)) as [[| |]|], (nm_find b classes); try exact F.
  destruct (_ && _); [exact (Forall_inv A)|exact F].
Qed.
