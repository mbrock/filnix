(** We compute the memory that the interpreter
    returns when a counted loop runs out of fuel.
    It charges for entering a block, so a trip
    that starts always finishes its stores before
    the next fuel test. This lets us compare two
    loop bodies even at budgets that stop before
    the loop returns. *)

From Stdlib Require Import List String Bool ZArith Lia Relations.Relation_Operators.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Coverage Validate.
From Backend Require Import Amd64Word Amd64Memory Amd64ByteIRSteps
  Amd64WordMoves Amd64MovesValid Amd64MovesIR Amd64MovesFuse Amd64CopyLoop Amd64CopyFuse
  Amd64CursorLoopVisits Amd64CopyIRStep Amd64CopyIRCount Amd64CopyEvidence Amd64Relay Amd64CountedIR.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma counted_prefix ge ins p inv effect memory n e i memory' result :
  body_effect ge ins p inv effect ->
  starts_trip e p i -> 0 <= i < size_modulus S64 ->
  Z.of_nat n < trips_left i -> inv memory ->
  (returns_from ge (counted_body ins (Z.of_nat n) e memory) memory' result <->
     memory' = repeat_effect effect memory (S n) /\ result = OutOfFuel).
Proof.
  intro Body. revert memory e i.
  induction n as [|n IH]; intros memory e i Known Range Short Grant.
  1: specialize (Body (Z.of_nat 0)).
  2: specialize (Body (Z.of_nat (S n))).
  all: destruct (Body e memory i Known Grant) as (later & Inputs & Valid & Steps).
  all:
    rewrite (ir_returns _ _ _ _ _ Steps),
      (ir_returns _ _ _ _ _ (count_down _ _ _ _ _ _ _ Inputs Range)).
  - apply returns_now. reflexivity.
  - destruct (decrement_trips i Range) as [Pos Value].
    assert (NextRange : 0 <= decrement_word i < size_modulus S64) by lia.
    pose proof (proj2 (Z.eqb_neq (decrement_word i) 0) ltac:(lia)) as More.
    rewrite More.
    destruct (counted_again ge ins (Z.of_nat (S n)) later (effect memory) p i _ Inputs
      NextRange ltac:(lia)) as (fresh & Ready & Enter).
    rewrite (returns_after _ _ _ _ _ Enter).
    replace (Z.of_nat (S n) - 1) with (Z.of_nat n) by lia.
    apply (IH _ _ _ Ready NextRange); [|exact Valid].
    unfold trips_left at 1. rewrite More. lia.
Qed.


Lemma counted_before_loop ge ins memory p count fuel memory' result :
  binds_count ins p count -> 0 <= fuel < 2 ->
  (counted_run ge ins memory p count fuel memory' result <->
     memory' = memory /\ result = OutOfFuel).
Proof.
  intros Call Short.
  set (f := relay_loop ins).
  set (env := copy_arguments p count).
  set (first := mkFrame f env [] None (Enter (TAtom "entry") None)).
  assert (AtEntry : returns_from ge (mkConfig first [] memory fuel) memory' result <->
      memory' = memory /\ result = OutOfFuel).
  { assert (Cases : fuel = 0 \/ fuel = 1) by lia.
    destruct Cases as [-> | ->]; [apply returns_now; reflexivity|].
    set (enter := mkConfig (mkFrame f env [] None (Exec (TAtom "entry") [] to_loop))
      [] memory 0).
    set (jump := mkConfig (mkFrame f env [] None (Enter (TAtom "loop") (Some (TAtom "entry"))))
      [] memory 0).
    assert (Entry : step ge (mkConfig first [] memory 1) = Next enter) by reflexivity.
    assert (Go : step ge enter = Next jump) by reflexivity.
    rewrite (returns_after _ _ _ _ _ Entry), (returns_after _ _ _ _ _ Go).
    apply returns_now. reflexivity. }
  unfold counted_run. unfold binds_count in Call. rewrite Call. fold f env first.
  rewrite <- AtEntry. split.
  - intros (fr & Found & Run). now injection Found as <-.
  - intro Run. exists first. now split.
Qed.


(** ## Two bodies with the same effect

    A transformation can remove instructions
    inside the loop without changing the block
    entries. We only need an invariant that
    holds initially and a proof that each body
    realizes the same transformation of memory. *)

Theorem counted_short ge ins p inv effect memory count fuel memory' result :
  binds_count ins p count -> body_effect ge ins p inv effect -> inv memory ->
  0 <= count < size_modulus S64 -> 2 <= fuel < trips_left count + 2 ->
  (counted_run ge ins memory p count fuel memory' result <->
     memory' = repeat_effect effect memory (S (Z.to_nat (fuel - 2))) /\ result = OutOfFuel).
Proof.
  intros Call Body Valid Range Short.
  rewrite (counted_first ge ins memory p count fuel _ _ Call Range (proj1 Short)).
  pose proof (counted_prefix ge ins p inv effect memory (Z.to_nat (fuel - 2)) _ count
    memory' result Body (first_values p count) Range ltac:(lia) Valid) as Prefix.
  now rewrite Z2Nat.id in Prefix by lia.
Qed.

Theorem counted_agree ge ins ge' ins' p inv effect memory count fuel memory' result :
  binds_count ins p count -> binds_count ins' p count ->
  body_effect ge ins p inv effect -> body_effect ge' ins' p inv effect ->
  inv memory -> 0 <= count < size_modulus S64 -> 0 <= fuel ->
  (counted_run ge ins memory p count fuel memory' result <->
   counted_run ge' ins' memory p count fuel memory' result).
Proof.
  intros Call Call' Body Body' Valid Range Fuel.
  destruct (Z_lt_ge_dec fuel 2) as [Early|Enter].
  - rewrite (counted_before_loop ge _ memory _ _ fuel _ _ Call ltac:(lia)).
    symmetry. apply counted_before_loop; [exact Call'|lia].
  - destruct (Z_lt_ge_dec fuel (trips_left count + 2)) as [Short|Enough].
    + rewrite (counted_short _ _ _ _ _ _ _ fuel _ _ Call Body Valid Range ltac:(lia)).
      symmetry. exact (counted_short _ _ _ _ _ _ _ fuel _ _ Call' Body' Valid Range ltac:(lia)).
    + rewrite (counted_result _ _ _ _ _ _ _ fuel _ _ Call Body Valid Range ltac:(lia)).
      symmetry. exact (counted_result _ _ _ _ _ _ _ fuel _ _ Call' Body' Valid Range ltac:(lia)).
Qed.
