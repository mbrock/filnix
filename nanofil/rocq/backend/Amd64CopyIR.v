(** The IR interpreter executes exactly the requested
    trips unless the check fails on entry. The memory
    at the end of one trip supplies the bytes for the
    next. Each trip can therefore observe the effects
    of every earlier store. *)

From Stdlib Require Import List String Bool ZArith Lia Relations.Relation_Operators.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Coverage Validate.
From Backend Require Import Amd64Word Amd64Memory Amd64ByteIRSteps
  Amd64WordMoves Amd64MovesValid Amd64MovesIR Amd64MovesFuse Amd64CopyLoop Amd64CopyFuse
  Amd64CursorLoopVisits Amd64CopyIRStep Amd64CopyIRCount Amd64CopyEvidence.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Fixpoint copied_memory base ms memory trips :=
  match trips with
  | O => memory
  | S k => copied_memory base ms (moved_memory base memory ms) k
  end.

Lemma finish_trips ge n s d ms memory p fuel e i k memory' result :
  starts_trip e p i -> 0 <= i < size_modulus S64 ->
  trip_number i = k -> Z.of_nat k <= fuel ->
  span_allowed memory p n -> Forall (fits_move n) (moves s d ms) ->
  (returns_from ge (at_trip n s d ms fuel e memory) memory' result <->
     memory' = copied_memory (ptr_addr p) (moves s d ms) memory k /\ result = RetVoid).
Proof.
  revert memory fuel e i.
  induction k as [|k IH]; intros memory fuel e i Known Range Count Fuel Grant Fits.
  - rewrite (count_remaining i Range) in Count. discriminate.
  - rewrite (count_remaining i Range) in Count. injection Count as Count.
    destruct (decrement_trips i Range) as [Pos Value].
    assert (NextRange : 0 <= decrement_word i < size_modulus S64) by lia.
    destruct (trip_payload ge (copy_loop n s d ms) fuel e n memory p i s d ms copy_count
      Known Grant Fits) as (later & Inputs & Valid & Body).
    unfold at_trip. rewrite (ir_returns _ _ _ _ _ Body),
      (ir_returns _ _ _ _ _ (count_down _ _ _ _ _ _ _ Inputs Range)).
    destruct (decrement_word i =? 0) eqn:Zero.
    + apply Z.eqb_eq in Zero. assert (Stop : k = O) by lia. rewrite Stop.
      apply finish_exit. lia.
    + apply Z.eqb_neq in Zero.
      destruct (enter_again ge n s d ms fuel later (moved_memory (ptr_addr p) memory (moves s d ms))
        p i _ Inputs NextRange ltac:(lia))
        as (fresh & Ready & Enter).
      rewrite (returns_after _ _ _ _ _ Enter).
      cbn [copied_memory]. apply (IH _ _ _ _ Ready NextRange).
      * unfold trip_number, trips_left. now rewrite (proj2 (Z.eqb_neq _ _) Zero).
      * lia.
      * exact Valid.
      * exact Fits.
Qed.


(** ## Calling the function

    The interpreter spends one unit of fuel at each
    block entry. The entry and exit blocks together
    require two more units than the trip count. We
    use the actual argument binding and the first
    incoming edge of the [[phi]]. *)

Definition copy_env n s d ms := mkGenv (loop_module n s d ms) [] InterpRuntime.free.

Definition run_copy n s d ms memory p count fuel memory' result :=
  exists fr, call_frame (copy_loop n s d ms) [WPtr p; WInt count] = Some fr /\
    returns_from (copy_env n s d ms) (mkConfig fr [] memory fuel) memory' result.

Definition copy_arguments p count :=
  [(TAtom "count",WInt count); (TAtom "p",WPtr p)].
Definition copy_phi_inputs p count := put (TAtom "i") (WInt count) (copy_arguments p count).

Lemma copy_call n s d ms p count :
  call_frame (copy_loop n s d ms) [WPtr p; WInt count] =
    Some (mkFrame (copy_loop n s d ms) (copy_arguments p count) [] None
      (Enter (TAtom "entry") None)).
Proof.
  assert (Empty : local_objects (copy_loop n s d ms) = []).
  { unfold local_objects. cbn [copy_loop copy_trip move_insts fn_blocks b_insts flat_map app].
    rewrite flat_map_app, moves_flat_nil by (intros [[] z]; reflexivity). reflexivity. }
  unfold call_frame. rewrite Empty, copy_fixed. reflexivity.
Qed.

Lemma copy_first n s d ms memory p count fuel memory' result :
  0 <= count < size_modulus S64 -> 2 <= fuel ->
  (run_copy n s d ms memory p count fuel memory' result <->
   returns_from (copy_env n s d ms)
     (at_trip n s d ms (fuel - 2) (copy_phi_inputs p count) memory) memory' result).
Proof.
  intros Range Enough.
  set (ge := copy_env n s d ms). set (f := copy_loop n s d ms).
  set (env := copy_arguments p count).
  set (first := mkFrame f env [] None (Enter (TAtom "entry") None)).
  set (enter := mkConfig (mkFrame f env [] None (Exec (TAtom "entry") [] to_loop))
    [] memory (fuel - 1)).
  set (jump := mkConfig (mkFrame f env [] None (Enter (TAtom "loop") (Some (TAtom "entry"))))
    [] memory (fuel - 1)).
  assert (Entry : step ge (mkConfig first [] memory fuel) = Next enter).
  { cbn -[Z.eqb Z.sub]. now rewrite (proj2 (Z.eqb_neq fuel 0) ltac:(lia)). }
  assert (Go : step ge enter = Next jump) by reflexivity.
  assert (Header : step ge jump = Next (at_trip n s d ms (fuel - 2) (copy_phi_inputs p count) memory)).
  { cbn -[Z.eqb Z.sub Z.modulo].
    rewrite (proj2 (Z.eqb_neq (fuel-1) 0) ltac:(lia)). cbn -[Z.sub Z.modulo].
    rewrite (Z.mod_small count 18446744073709551616 Range).
    replace (fuel - 1 - 1) with (fuel - 2) by lia. reflexivity. }
  unfold run_copy. rewrite copy_call. fold f env ge first.
  rewrite <- (returns_after _ _ _ _ _ Header), <- (returns_after _ _ _ _ _ Go),
    <- (returns_after _ _ _ _ _ Entry).
  split.
  - intros (fr & Found & Run). now injection Found as <-.
  - intro Run. exists first. now split.
Qed.

Lemma first_values p count : starts_trip (copy_phi_inputs p count) p count.
Proof. now split. Qed.

Theorem successful_copy n s d ms memory p count fuel memory' result :
  valid (loop_module n s d ms) = Some true ->
  0 <= count < size_modulus S64 -> trips_left count + 2 <= fuel ->
  span_allowed memory p n ->
  (run_copy n s d ms memory p count fuel memory' result <->
     memory' = copied_memory (ptr_addr p) (moves s d ms) memory (trip_number count) /\
     result = RetVoid).
Proof.
  intros Valid Range Enough Allow.
  destruct (decrement_trips count Range) as [Pos Value].
  rewrite copy_first by lia.
  apply (finish_trips _ _ _ _ _ _ _ _ _ count); try assumption.
  - apply first_values.
  - reflexivity.
  - unfold trip_number. lia.
  - exact (proj2 (copy_bounded _ _ _ _ Valid)).
Qed.

Theorem trapped_copy n s d ms memory p count fuel why memory' result :
  0 <= count < size_modulus S64 -> 2 <= fuel ->
  0 <= ptr_addr p < 18446744073709551616 ->
  access_res memory (ptr_addr p) (ptr_cap p) n Write 1 = Some (RTrap why) ->
  (run_copy n s d ms memory p count fuel memory' result <->
     memory' = memory /\ result = Trap why).
Proof.
  intros Range Enough Fits Denied.
  rewrite copy_first by assumption.
  apply returns_now. unfold at_trip.
  rewrite (trip_guard _ _ _ _ _ p count _ _ _ _ _ (first_values p count)).
  unfold raw_address. rewrite Z.add_0_r, Z.mod_small by exact Fits.
  now rewrite Denied.
Qed.
