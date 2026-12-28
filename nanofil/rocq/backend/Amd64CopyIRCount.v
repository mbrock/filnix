(** The loop tests the counter after subtracting one.
    If the caller supplies zero, the first decrement
    wraps and the loop makes a full turn through the
    unsigned word range. We count the initial trip
    and then reason about the remaining trips by
    induction. *)

From Stdlib Require Import List String Bool ZArith Lia Relations.Relation_Operators.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Coverage Validate.
From Backend Require Import Amd64Word Amd64Memory Amd64ByteIRSteps
  Amd64WordMoves Amd64MovesIR Amd64MovesFuse Amd64CopyLoop Amd64CopyFuse
  Amd64CursorLoopVisits Amd64CopyIRStep Amd64Relay.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition trip_number count := Z.to_nat (trips_left count).
Definition decrement_word i := wrap S64 (i - 1).

Lemma decrement_trips i :
  0 <= i < size_modulus S64 ->
  1 <= trips_left i <= size_modulus S64 /\ decrement_word i = trips_left i - 1.
Proof.
  intro Range. unfold trips_left, decrement_word.
  destruct (i =? 0) eqn:Zero.
  - apply Z.eqb_eq in Zero. rewrite Zero. split; [unfold size_modulus; cbn; lia|reflexivity].
  - apply Z.eqb_neq in Zero. rewrite wrap_small by lia. lia.
Qed.

Lemma count_remaining i :
  0 <= i < size_modulus S64 ->
  trip_number i = S (Z.to_nat (decrement_word i)).
Proof.
  intro Range. pose proof (decrement_trips i Range) as [Pos Value].
  unfold trip_number. lia.
Qed.

Example starts_at_zero : decrement_word 0 = 18446744073709551615.
Proof. reflexivity. Qed.

Definition counter_env e next := put (TAtom "next") (WInt next) e.
Definition flag_env e next :=
  put (TAtom "more") (WInt (if next =? 0 then 0 else 1)) (counter_env e next).

Lemma subtract_step ge f fuel e memory p i :
  starts_trip e p i -> 0 <= i < size_modulus S64 ->
  step ge (trip_config f fuel e memory copy_count) =
    Next (trip_config f fuel (counter_env e (decrement_word i)) memory (tl copy_count)).
Proof.
  intros [_ Count] Range.
  cbn -[lookup put Z.modulo Z.sub].
  rewrite Count. cbn -[lookup put Z.modulo Z.sub].


  now rewrite (Z.mod_small i 18446744073709551616 Range).
Qed.

Lemma compare_step ge f fuel e memory next :
  0 <= next < size_modulus S64 ->
  step ge (trip_config f fuel (counter_env e next) memory (tl copy_count)) =
    Next (trip_config f fuel (flag_env e next) memory []).
Proof.
  intro Range. cbn -[put lookup Z.modulo Z.eqb].
  unfold counter_env. rewrite lookup_put_name.
  cbn -[put lookup Z.modulo Z.eqb].
  rewrite (Z.mod_small next 18446744073709551616 Range).
  change (0 mod 18446744073709551616) with 0.
  unfold flag_env. destruct (next =? 0); reflexivity.
Qed.

Definition after_turn f fuel e memory l :=
  mkConfig (mkFrame f e [] None (Enter l (Some (TAtom "loop")))) [] memory fuel.

Lemma branch_step ge f fuel e memory next :
  step ge (trip_config f fuel (flag_env e next) memory []) =
    Next (after_turn f fuel (flag_env e next) memory
      (if next =? 0 then TAtom "exit" else TAtom "loop")).
Proof. unfold flag_env. destruct (next =? 0); reflexivity. Qed.

Theorem count_down ge f fuel e memory p i :
  starts_trip e p i -> 0 <= i < size_modulus S64 ->
  let next := decrement_word i in
  follows_ir ge (trip_config f fuel e memory copy_count)
    (after_turn f fuel (flag_env e next) memory
      (if next =? 0 then TAtom "exit" else TAtom "loop")).
Proof.
  intros Known Range next.
  destruct (decrement_trips i Range) as [Pos Value].
  assert (Less : 0 <= next < size_modulus S64) by (unfold next; lia).
  eapply Further; [exact (subtract_step _ _ _ _ _ _ _ Known Range)|].
  eapply Further; [apply compare_step; exact Less|].
  eapply Further; [apply branch_step|constructor].
Qed.


(** ## The destination of the branch

    A fresh block consumes one unit of interpreter
    fuel. The loop header selects the value of the
    subtraction when we come back from the loop.
    The return block has no [[phi]] to evaluate. *)

Definition counted_body ins fuel e memory :=
  trip_config (relay_loop ins) fuel e memory (ins ++ copy_count).

Lemma counted_again ge ins fuel e memory p i next :
  starts_trip e p i -> 0 <= next < size_modulus S64 -> 0 < fuel ->
  exists e', starts_trip e' p next /\
    step ge (after_turn (relay_loop ins) fuel (flag_env e next) memory (TAtom "loop")) =
      Next (counted_body ins (fuel - 1) e' memory).
Proof.
  intros [Base _] Range More.
  exists (put (TAtom "i") (WInt next) (flag_env e next)). split.
  - unfold starts_trip, flag_env, counter_env. rewrite !lookup_put_name, Base. now split.
  - cbn -[put lookup Z.modulo Z.eqb Z.sub].
    rewrite (proj2 (Z.eqb_neq fuel 0) ltac:(lia)).
    cbn -[put Z.modulo Z.eqb Z.sub].
    change (lookup (TAtom "next") (flag_env e next)) with (Some (WInt next)).
    cbn -[put Z.modulo Z.eqb Z.sub].
    now rewrite (Z.mod_small next 18446744073709551616 Range).
Qed.

Lemma counted_exit ge ins fuel e memory memory' result :
  0 < fuel ->
  (returns_from ge (after_turn (relay_loop ins) fuel e memory (TAtom "exit")) memory' result <->
     memory' = memory /\ result = RetVoid).
Proof.
  intro More.
  set (f := relay_loop ins).
  set (c := mkConfig (mkFrame f e [] None (Exec (TAtom "exit") [] JRetVoid))
    [] memory (fuel - 1)).
  assert (Go : step ge (after_turn f fuel e memory (TAtom "exit")) = Next c).
  { cbn -[Z.eqb]. now rewrite (proj2 (Z.eqb_neq fuel 0) ltac:(lia)). }
  rewrite (returns_after _ _ _ _ _ Go). apply returns_now. reflexivity.
Qed.


(** The earlier copy loop is the special case that
    uses one checked span for every move. *)

Definition at_trip n s d ms := counted_body (move_insts n s d ms).

Lemma enter_again ge n s d ms fuel e memory p i next :
  starts_trip e p i -> 0 <= next < size_modulus S64 -> 0 < fuel ->
  exists e', starts_trip e' p next /\
    step ge (after_turn (copy_loop n s d ms) fuel (flag_env e next) memory (TAtom "loop")) =
      Next (at_trip n s d ms (fuel - 1) e' memory).
Proof. exact (counted_again ge (move_insts n s d ms) fuel e memory p i next). Qed.

Lemma finish_exit ge n s d ms fuel e memory memory' result :
  0 < fuel ->
  (returns_from ge (after_turn (copy_loop n s d ms) fuel e memory (TAtom "exit")) memory' result <->
     memory' = memory /\ result = RetVoid).
Proof. exact (counted_exit ge (move_insts n s d ms) fuel e memory memory' result). Qed.
