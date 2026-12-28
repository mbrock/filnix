(** We prove an interpreter rule for a counted
    loop with a pointer and a counter. The body
    supplies one memory transformation and an
    invariant that it preserves. The rule accounts
    for the [[phi]], the decrement and the branch,
    including an initial count of zero. *)

From Stdlib Require Import List String Bool ZArith Lia Relations.Relation_Operators.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Coverage Validate.
From Backend Require Import Amd64Word Amd64Memory Amd64ByteIRSteps
  Amd64WordMoves Amd64MovesValid Amd64MovesIR Amd64MovesFuse Amd64CopyLoop Amd64CopyFuse
  Amd64CursorLoopVisits Amd64CopyIRStep Amd64CopyIRCount Amd64CopyEvidence Amd64Relay.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Fixpoint repeat_effect (effect : Memory.mem -> Memory.mem) memory trips :=
  match trips with
  | O => memory
  | S k => repeat_effect effect (effect memory) k
  end.

Definition body_effect ge ins p (inv : Memory.mem -> Prop) (effect : Memory.mem -> Memory.mem) :=
  forall fuel e memory i, starts_trip e p i -> inv memory ->
  exists later, starts_trip later p i /\ inv (effect memory) /\
    follows_ir ge (counted_body ins fuel e memory)
      (trip_config (relay_loop ins) fuel later (effect memory) copy_count).

Lemma counted_trips ge ins p inv effect memory fuel e i k memory' result :
  body_effect ge ins p inv effect ->
  starts_trip e p i -> 0 <= i < size_modulus S64 ->
  trip_number i = k -> Z.of_nat k <= fuel -> inv memory ->
  (returns_from ge (counted_body ins fuel e memory) memory' result <->
     memory' = repeat_effect effect memory k /\ result = RetVoid).
Proof.
  intro Body. revert memory fuel e i.
  induction k as [|k IH]; intros memory fuel e i Known Range Count Fuel Grant.
  - rewrite (count_remaining i Range) in Count. discriminate.
  - rewrite (count_remaining i Range) in Count. injection Count as Count.
    destruct (decrement_trips i Range) as [Pos Value].
    assert (NextRange : 0 <= decrement_word i < size_modulus S64) by lia.
    destruct (Body fuel e memory i Known Grant) as (later & Inputs & Valid & Steps).
    rewrite (ir_returns _ _ _ _ _ Steps),
      (ir_returns _ _ _ _ _ (count_down _ _ _ _ _ _ _ Inputs Range)).
    destruct (decrement_word i =? 0) eqn:Zero.
    + apply Z.eqb_eq in Zero. assert (Stop : k = O) by lia. rewrite Stop.
      apply counted_exit. lia.
    + apply Z.eqb_neq in Zero.
      destruct (counted_again ge ins fuel later (effect memory) p i _ Inputs NextRange ltac:(lia))
        as (fresh & Ready & Enter).
      rewrite (returns_after _ _ _ _ _ Enter).
      cbn [repeat_effect]. apply (IH _ _ _ _ Ready NextRange).
      * unfold trip_number, trips_left. now rewrite (proj2 (Z.eqb_neq _ _) Zero).
      * lia.
      * exact Valid.
Qed.

(** ## Entry and exit

    The interpreter spends one unit of fuel at
    each block entry. The entry and exit blocks
    together account for two units in addition
    to the number of trips. *)

Definition copy_arguments p count :=
  [(TAtom "count",WInt count); (TAtom "p",WPtr p)].
Definition copy_phi_inputs p count := put (TAtom "i") (WInt count) (copy_arguments p count).

Definition binds_count ins p count :=
  call_frame (relay_loop ins) [WPtr p; WInt count] =
    Some (mkFrame (relay_loop ins) (copy_arguments p count) [] None
      (Enter (TAtom "entry") None)).

Definition counted_run ge ins memory p count fuel memory' result :=
  exists fr, call_frame (relay_loop ins) [WPtr p; WInt count] = Some fr /\
    returns_from ge (mkConfig fr [] memory fuel) memory' result.

Lemma counted_first ge ins memory p count fuel memory' result :
  binds_count ins p count -> 0 <= count < size_modulus S64 -> 2 <= fuel ->
  (counted_run ge ins memory p count fuel memory' result <->
   returns_from ge
     (counted_body ins (fuel - 2) (copy_phi_inputs p count) memory) memory' result).
Proof.
  intros Call Range Enough.
  set (f := relay_loop ins).
  set (env := copy_arguments p count).
  set (first := mkFrame f env [] None (Enter (TAtom "entry") None)).
  set (enter := mkConfig (mkFrame f env [] None (Exec (TAtom "entry") [] to_loop))
    [] memory (fuel - 1)).
  set (jump := mkConfig (mkFrame f env [] None (Enter (TAtom "loop") (Some (TAtom "entry"))))
    [] memory (fuel - 1)).
  assert (Entry : step ge (mkConfig first [] memory fuel) = Next enter).
  { cbn -[Z.eqb Z.sub]. now rewrite (proj2 (Z.eqb_neq fuel 0) ltac:(lia)). }
  assert (Go : step ge enter = Next jump) by reflexivity.
  assert (Header : step ge jump = Next (counted_body ins (fuel - 2) (copy_phi_inputs p count) memory)).
  { cbn -[Z.eqb Z.sub Z.modulo].
    rewrite (proj2 (Z.eqb_neq (fuel-1) 0) ltac:(lia)). cbn -[Z.sub Z.modulo].
    rewrite (Z.mod_small count 18446744073709551616 Range).
    replace (fuel - 1 - 1) with (fuel - 2) by lia. reflexivity. }
  unfold counted_run. unfold binds_count in Call. rewrite Call. fold f env first.
  rewrite <- (returns_after _ _ _ _ _ Header), <- (returns_after _ _ _ _ _ Go),
    <- (returns_after _ _ _ _ _ Entry).
  split.
  - intros (fr & Found & Run). now injection Found as <-.
  - intro Run. exists first. now split.
Qed.

Lemma first_values p count : starts_trip (copy_phi_inputs p count) p count.
Proof. now split. Qed.

Theorem counted_result ge ins p inv effect memory count fuel memory' result :
  binds_count ins p count -> body_effect ge ins p inv effect -> inv memory ->
  0 <= count < size_modulus S64 -> trips_left count + 2 <= fuel ->
  (counted_run ge ins memory p count fuel memory' result <->
     memory' = repeat_effect effect memory (trip_number count) /\ result = RetVoid).
Proof.
  intros Call Body Valid Range Enough. pose proof (decrement_trips count Range) as [Pos _].
  rewrite (counted_first ge ins memory p count fuel _ _ Call Range ltac:(lia)).
  eapply counted_trips; [exact Body|apply first_values|exact Range|reflexivity| |exact Valid].
  unfold trip_number. lia.
Qed.
