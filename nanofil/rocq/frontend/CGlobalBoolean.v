(** A boolean comparison can reuse another temporary of the same
    class or negate an earlier comparison. The equivalence list supplies
    the temporary name and the definition table supplies the operands. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Semantics.
From Backend Require Import Text Order Pizlonate Liveness TermCfg Escape Promote Copy GetterSource GetterCopies.
From Opt Require Import OptIr Simplify.
From Frontend Require Import CGlobalTerms CGlobalAddress CGlobalArithmetic.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Lemma same classes k eqs : names eqs -> success clean (same_class_temp classes k eqs).
Proof.
  intro A. induction A as [|[ty e] xs H A IH]; [exact I|]. cbn [same_class_temp].
  destruct (nm_find _ _); [destruct (term_eqb _ _); [exact H|exact IH]|exact IH].
Qed.
Lemma mirror c : success clean (mirrored_cond c).
Proof. destruct c; cbn [mirrored_cond]; branches; constructor. Qed.
Lemma negate c : success clean (negated_cond c).
Proof. destruct c; cbn [negated_cond]; branches; constructor. Qed.

Lemma boolean c ck k args classes bs defs : booleans bs -> table main (sd_main defs) -> Forall clean args ->
  success simplified_ok (boolean_cmp c ck k args classes bs defs).
Proof.
  intros B M A. destruct args as [|x [|y [|]]]; try exact I. unpack. cbn [boolean_cmp].
  pose proof (CGlobalAddress.temps x ltac:(assumption)) as T. destruct (tmp_name x) as [|b [|]].
  1,3: branches; cbn [success simplified_ok]; assemble.
  assert (K : clean b) by exact (Forall_inv T).
  match goal with |- success _ (match tmp_name y with [] => ?a | _ => _ end) =>
    assert (F : success simplified_ok a); [|destruct (tmp_name y) as [|t [|]]; try exact F; branches; cbn [success simplified_ok]; assemble] end.
  destruct (const_int y); [|exact I]. destruct (_ && _); [cbn [success simplified_ok]; assemble|].
  destruct (_ && _); [cbn [success simplified_ok]; assemble|]. destruct (nm_find b bs) eqn:E; [|exact I].
  match goal with |- success _ (match ?truth with _ => _ end) => destruct truth as [[]|]; [| |exact I] end.
  - pose proof (same classes k ((k,b)::l) ltac:(constructor; [exact K|exact (B _ _ E)])) as S.
    destruct (same_class_temp _ _ _); [cbn [success simplified_ok tmp]; cbn [success] in S; assemble|exact I].
  - match goal with |- success _ (match nm_find _ _ with None => ?rest | _ => _ end) =>
      assert (IH : success simplified_ok rest) end.
    { clear E. induction l as [|[ty e] ps IH]; [exact I|]. cbn beta iota zeta.
      destruct (nm_find e (sd_main defs)) as [[c0 ck0 a v| |]|] eqn:N; try exact IH.
      destruct (M _ _ N) as (C & X & Y). pose proof (negate c0) as P. destruct (negated_cond _); [|exact I].
      cbn [success simplified_ok] in *. assemble. }
    destruct (nm_find b (sd_main defs)) as [[c0 ck0 a v| |]|] eqn:N; try exact IH.
    destruct (M _ _ N) as (C & X & Y). pose proof (negate c0) as P. destruct (negated_cond _); [|exact I].
    cbn [success simplified_ok] in *. assemble.
Qed.
