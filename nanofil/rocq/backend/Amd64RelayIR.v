(** We run the validated relay loop from its
    ordinary IR call frame. A failed write check
    leaves memory unchanged even though the load
    has already run. If both checks pass, the loop
    applies the same sequence of word moves to
    the current memory on each trip. *)

From Stdlib Require Import List String Bool ZArith Lia Relations.Relation_Operators.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Coverage Validate.
From Backend Require Import Amd64Word Amd64Memory Amd64ByteIRSteps
  Amd64WordMoves Amd64MovesValid Amd64MovesIR Amd64MovesFuse Amd64CopyLoop Amd64CopyFuse
  Amd64CursorLoopVisits Amd64CopyIRStep Amd64CopyIRCount Amd64CopyEvidence Amd64Relay
  Amd64Access Amd64IR Amd64Overlay Amd64TwinWords Amd64TwinValid Amd64RelayFuse
  Amd64RelayEvidence Amd64CountedIR Amd64RelayPermission Amd64RelayIRStep
  Amd64CopyIR.
From Nanofil Require Identity Renew.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition relay_env d ws := mkGenv (relay_module d ws) [] InterpRuntime.free.
Definition run_relay d ws := counted_run (relay_env d ws) (relay_body d ws).

Lemma relay_call d ws p count : binds_count (relay_body d ws) p count.
Proof.
  assert (Empty : local_objects (relay_program d ws) = []).
  { unfold local_objects.
    cbn [relay_program relay_loop relay_trip relay_body relay_load fn_blocks b_insts flat_map app].
    induction ws; [|exact IHws]. unfold relay_proof. now destruct (d =? 0). }
  unfold binds_count, call_frame. fold (relay_program d ws). rewrite Empty, relay_fixed. reflexivity.
Qed.

Theorem successful_relay d ws m p count fuel m' result :
  -2147483648 <= d <= 2147483647 -> valid (relay_module d ws) = Some true ->
  0 <= count < size_modulus S64 -> trips_left count + 2 <= fuel ->
  relay_grant m p d ->
  (run_relay d ws m p count fuel m' result <->
     m' = copied_memory (ptr_addr p) (relay_moves d ws) m (trip_number count) /\
     result = RetVoid).
Proof.
  intros Fits Valid Range Enough Grant.
  exact (counted_result _ _ _ _ _ _ _ _ _ _ (relay_call d ws p count)
    (relay_effect_step (relay_env d ws) d ws p Fits Valid) Grant Range Enough).
Qed.

Lemma relay_read_denied d ws m p count fuel why m' result :
  0 <= count < size_modulus S64 -> 2 <= fuel ->
  0 <= ptr_addr p < 2 ^ 64 -> relay_read_result m p = Some (RTrap why) ->
  (run_relay d ws m p count fuel m' result <-> m' = m /\ result = Trap why).
Proof.
  intros Range Enough Addr Denied.
  unfold run_relay. rewrite (counted_first _ _ _ _ _ _ _ _ (relay_call d ws p count) Range Enough).
  apply returns_now. unfold counted_body, relay_body. rewrite <- app_assoc.
  exact (relay_check_step _ _ _ _ _ _ _ _ _ _ (first_values p count) Addr Denied).
Qed.

Lemma relay_write_denied d ws m p count fuel why m' result :
  -2147483648 <= d <= 2147483647 -> valid (relay_module d ws) = Some true ->
  0 <= count < size_modulus S64 -> 2 <= fuel ->
  0 <= ptr_addr p < 2 ^ 64 -> objects_fit (m_regions m) -> freed_empty (m_regions m) ->
  relay_read_result m p = Some ok -> relay_write_result m p d = Some (RTrap why) ->
  (run_relay d ws m p count fuel m' result <-> m' = m /\ result = Trap why).
Proof.
  intros Fits Valid Range Enough Addr Small Empty Load Denied.
  pose proof (relay_prior m p d Addr Small Empty Load (relay_justified _ _ Fits Valid)) as Prior.
  unfold run_relay. rewrite (counted_first _ _ _ _ _ _ _ _ (relay_call d ws p count) Range Enough).
  unfold counted_body, relay_body. rewrite <- app_assoc.
  rewrite (ir_returns _ _ _ _ _ (relay_before_test _ _ _ _ _ _ _ d _ (first_values p count)
    Addr Load)).
  apply returns_now. exact (relay_write_check _ _ _ _ _ _ _ _ _ Addr Load Prior Denied).
Qed.


(** ## The three paths

    We record which guard failed as well as the
    reason for the trap. The native execution
    must account for the earlier load only when
    the first check succeeds. *)

Inductive relay_path m p d : option (rights * reason) -> Prop :=
| RelayReadTrap why :
    relay_read_result m p = Some (RTrap why) -> relay_path m p d (Some (Read,why))
| RelayWriteTrap why :
    relay_read_result m p = Some ok ->
    relay_write_result m p d = Some (RTrap why) -> relay_path m p d (Some (Write,why))
| RelayGranted :
    relay_read_result m p = Some ok -> relay_write_result m p d = Some ok -> relay_path m p d None.

Definition relay_memory d ws m p count (path : option (rights * reason)) :=
  match path with
  | Some _ => m
  | None => copied_memory (ptr_addr p) (relay_moves d ws) m (trip_number count)
  end.

Definition relay_answer (path : option (rights * reason)) :=
  match path with
  | Some (_,why) => Trap why
  | None => RetVoid
  end.

Theorem relay_interpreted d ws m p count path :
  -2147483648 <= d <= 2147483647 -> valid (relay_module d ws) = Some true ->
  0 <= count < size_modulus S64 ->
  0 <= ptr_addr p < 2 ^ 64 -> objects_fit (m_regions m) -> freed_empty (m_regions m) ->
  relay_path m p d path -> forall fuel, trips_left count + 2 <= fuel ->
  forall m' result, run_relay d ws m p count fuel m' result <->
     m' = relay_memory d ws m p count path /\ result = relay_answer path.
Proof.
  intros Fits Valid Range Addr Small Empty Path fuel Enough m' result.
  pose proof (decrement_trips count Range) as [Positive _].
  destruct Path as [why Denied|why Load Denied|Load Store].
  - exact (relay_read_denied d ws m p count fuel why m' result Range ltac:(lia) Addr Denied).
  - exact (relay_write_denied d ws m p count fuel why m' result Fits Valid Range ltac:(lia)
      Addr Small Empty Load Denied).
  - apply successful_relay; try assumption. now constructor.
Qed.
