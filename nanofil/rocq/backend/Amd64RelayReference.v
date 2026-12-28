(** We compare the IR that checks each word
    separately with the IR that reuses bounds.
    Both paths reach the same first failing
    check, if there is one. On success we use
    the common memory effect to prove equality
    for every interpreter fuel budget. *)

From Stdlib Require Import List String Bool ZArith Lia Relations.Relation_Operators.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Coverage Validate.
From Backend Require Import Amd64Word Amd64Memory Amd64ByteIRSteps
  Amd64WordMoves Amd64MovesValid Amd64MovesIR Amd64MovesFuse Amd64CopyLoop Amd64CopyFuse
  Amd64CursorLoopVisits Amd64CopyIRStep Amd64CopyIRCount Amd64CopyEvidence Amd64Relay
  Amd64Access Amd64IR Amd64Overlay Amd64TwinWords Amd64TwinValid Amd64RelayFuse
  Amd64RelayEvidence Amd64CountedIR Amd64RelayPermission Amd64RelayIRStep
  Amd64CopyIR Amd64RelayIR Amd64RelayNames Amd64RelayInsert Amd64CountedFuel
  Amd64RelayBaseline.
From Nanofil Require Identity Renew.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition baseline_env d ws := mkGenv (relay_inserted d ws) [] InterpRuntime.free.
Definition run_reference d ws := counted_run (baseline_env d ws) (baseline_body d ws).

Lemma baseline_call d ws p count : binds_count (baseline_body d ws) p count.
Proof.
  assert (Empty : local_objects (checked_relay d ws) = []).
  { unfold local_objects.
    cbn [checked_relay relay_loop relay_trip relay_load fn_blocks b_insts flat_map app relay_checks].
    generalize (1 + 1). induction ws as [|to ws IH]; intro j; [reflexivity|exact (IH (j+1))]. }
  assert (Fixed : variadic_func (checked_relay d ws) = false).
  { clear Empty. unfold variadic_func.
    cbn [checked_relay relay_loop relay_trip fn_ret fn_blocks b_insts relay_load app map existsb orb
      relay_checks].
    generalize (1 + 1). induction ws as [|to ws IH]; intro j; [reflexivity|exact (IH (j+1))]. }
  unfold binds_count, call_frame, baseline_body. fold (checked_relay d ws).
  rewrite Empty, Fixed. reflexivity.
Qed.


Lemma baseline_read_denied d ws m p count fuel why m' result :
  0 <= count < size_modulus S64 -> 2 <= fuel ->
  0 <= ptr_addr p < 2 ^ 64 -> relay_read_result m p = Some (RTrap why) ->
  (run_reference d ws m p count fuel m' result <-> m' = m /\ result = Trap why).
Proof.
  intros Range Enough Addr Denied.
  unfold run_reference. rewrite (counted_first _ _ _ _ _ _ _ _ (baseline_call d ws p count)
    Range Enough).
  apply returns_now. unfold counted_body, baseline_body. rewrite <- app_assoc.
  exact (relay_check_step _ _ _ _ _ _ _ _ _ _ (first_values p count) Addr Denied).
Qed.

Lemma baseline_write_denied d ws m p count fuel why m' result :
  0 <= count < size_modulus S64 -> 2 <= fuel ->
  0 <= ptr_addr p < 2 ^ 64 ->
  relay_read_result m p = Some ok -> relay_write_result m p d = Some (RTrap why) ->
  (run_reference d ws m p count fuel m' result <-> m' = m /\ result = Trap why).
Proof.
  intros Range Enough Addr Load Denied.
  unfold run_reference. rewrite (counted_first _ _ _ _ _ _ _ _ (baseline_call d ws p count)
    Range Enough).
  unfold counted_body, baseline_body. rewrite <- app_assoc.
  rewrite (ir_returns _ _ _ _ _ (relay_before_test _ _ _ _ _ _ _ d _ (first_values p count)
    Addr Load)).
  apply returns_now.
  exact (baseline_check _ _ _ _ m p d count _ 1 Derived _ (RTrap why)
    (baseline_start _ _ _ _ m (first_values p count)) (relay_word p d) Denied).
Qed.


(** ## Preservation of every observation

    The optimizer can change which pointer a
    store uses when both pointers are equal.
    We compare the displacements of the moves
    before applying the common loop rule. *)

Theorem checks_preserve_relay d ws m p count path :
  -2147483648 <= d <= 2147483647 -> valid (relay_final d ws) = Some true ->
  0 <= count < size_modulus S64 ->
  0 <= ptr_addr p < 2 ^ 64 -> objects_fit (m_regions m) -> freed_empty (m_regions m) ->
  relay_path m p d path -> forall fuel, 0 <= fuel ->
  forall m' result, run_reference d ws m p count fuel m' result <->
     run_relay d (map (relay_at d) ws) m p count fuel m' result.
Proof.
  intros Fits Valid Range Addr Small Empty Path fuel Fuel m' result.
  set (targets := map (relay_at d) ws).
  destruct (Z_lt_ge_dec fuel 2) as [Early|Enough].
  - unfold run_reference, run_relay.
    rewrite (counted_before_loop _ _ m _ _ fuel _ _ (baseline_call d ws p count) ltac:(lia)).
    symmetry. apply counted_before_loop; [apply relay_call|lia].
  - assert (Entered : 2 <= fuel) by lia.
    destruct Path as [why Denied|why Load Denied|Load Store].
    + rewrite (baseline_read_denied _ _ _ _ _ _ _ _ _ Range Entered Addr Denied).
      symmetry. exact (relay_read_denied _ _ _ _ _ _ _ _ _ Range Entered Addr Denied).
    + rewrite (baseline_write_denied _ _ _ _ _ _ _ _ _ Range Entered Addr Load Denied).
      symmetry. exact (relay_write_denied _ _ _ _ _ _ _ _ _ Fits Valid Range Entered Addr Small
        Empty Load Denied).
    + pose proof (relay_effect_step (relay_env d targets) d targets p Fits Valid) as Body.
      unfold targets in Body. rewrite same_relay_moves in Body.
      assert (Grant : relay_grant m p d) by (constructor; assumption).
      exact (counted_agree (baseline_env d ws) (baseline_body d ws) (relay_env d targets)
        (relay_body d targets) p (fun m => relay_grant m p d)
        (fun m => moved_memory (ptr_addr p) m (relay_moves d ws)) m count fuel m' result (baseline_call d ws p count)
        (relay_call d targets p count) (baseline_effect _ _ _ _ Fits) Body
        Grant Range Fuel).
Qed.
