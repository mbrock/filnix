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
From Backend Require Export Amd64CountedIR.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition copied_memory base ms := repeat_effect (fun memory => moved_memory base memory ms).

Lemma copy_effect_step ge n s d ms p :
  Forall (fits_move n) (moves s d ms) ->
  body_effect ge (move_insts n s d ms) p (fun memory => span_allowed memory p n)
    (fun memory => moved_memory (ptr_addr p) memory (moves s d ms)).
Proof.
  intros Fits fuel e memory i Known Grant.
  exact (trip_payload ge (copy_loop n s d ms) fuel e n memory p i s d ms copy_count
    Known Grant Fits).
Qed.

Lemma finish_trips ge n s d ms memory p fuel e i k memory' result :
  starts_trip e p i -> 0 <= i < size_modulus S64 ->
  trip_number i = k -> Z.of_nat k <= fuel ->
  span_allowed memory p n -> Forall (fits_move n) (moves s d ms) ->
  (returns_from ge (at_trip n s d ms fuel e memory) memory' result <->
     memory' = copied_memory (ptr_addr p) (moves s d ms) memory k /\ result = RetVoid).
Proof.
  intros Known Range Count Fuel Grant Fits.
  exact (counted_trips _ _ _ _ _ _ _ _ _ _ _ _
    (copy_effect_step ge n s d ms p Fits) Known Range Count Fuel Grant).
Qed.

Definition copy_env n s d ms := mkGenv (loop_module n s d ms) [] InterpRuntime.free.

Definition run_copy n s d ms memory p count fuel memory' result :=
  exists fr, call_frame (copy_loop n s d ms) [WPtr p; WInt count] = Some fr /\
    returns_from (copy_env n s d ms) (mkConfig fr [] memory fuel) memory' result.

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
  exact (counted_first (copy_env n s d ms) (move_insts n s d ms) memory p count fuel _ _
    (copy_call n s d ms p count)).
Qed.

Theorem successful_copy n s d ms memory p count fuel memory' result :
  valid (loop_module n s d ms) = Some true ->
  0 <= count < size_modulus S64 -> trips_left count + 2 <= fuel ->
  span_allowed memory p n ->
  (run_copy n s d ms memory p count fuel memory' result <->
     memory' = copied_memory (ptr_addr p) (moves s d ms) memory (trip_number count) /\
     result = RetVoid).
Proof.
  intros Valid Range Enough Allow.
  pose proof (proj2 (copy_bounded _ _ _ _ Valid)) as Fits.
  exact (counted_result (copy_env n s d ms) (move_insts n s d ms) p _ _ memory count fuel
    memory' result (copy_call n s d ms p count) (copy_effect_step _ _ _ _ _ _ Fits)
    Allow Range Enough).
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
  apply returns_now. unfold at_trip, counted_body.
  rewrite (trip_guard _ _ _ _ _ p count _ _ _ _ _ (first_values p count)).
  unfold raw_address. rewrite Z.add_0_r, Z.mod_small by exact Fits.
  now rewrite Denied.
Qed.
