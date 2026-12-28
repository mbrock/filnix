(** We run the IR that the check inserter
    produces, before any check optimization.
    Each store has its own full check. Once the
    load and the first store have permission,
    none of the remaining checks can fail.
    We prove this with the same memory effect
    that describes the optimized loop. *)

From Stdlib Require Import List String Bool ZArith Lia Relations.Relation_Operators.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Coverage Validate.
From Backend Require Import Amd64Word Amd64Memory Amd64ByteIRSteps
  Amd64WordMoves Amd64MovesValid Amd64MovesIR Amd64MovesFuse Amd64CopyLoop Amd64CopyFuse
  Amd64CursorLoopVisits Amd64CopyIRStep Amd64CopyIRCount Amd64CopyEvidence Amd64Relay
  Amd64Access Amd64IR Amd64Overlay Amd64TwinWords Amd64TwinValid Amd64RelayFuse
  Amd64RelayEvidence Amd64CountedIR Amd64RelayPermission Amd64RelayIRStep
  Amd64CopyIR Amd64RelayIR Amd64RelayNames Amd64RelayInsert.
From Nanofil Require Identity Renew.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition baseline_body d ws := relay_load d ++ relay_checks 1 (Derived :: ws).

Definition baseline_values e p d i st :=
  starts_trip e p i /\
  lookup (TAtom "a") e = Some (WPtr (relay_pointer p d)) /\
  lookup (TAtom "y") e = Some (WInt (buffer_word st)).

Lemma baseline_start e p d i m :
  starts_trip e p i ->
  baseline_values (relay_shifted e p m d) p d i
    (move_at (ptr_addr p) (BufferState m 0) (Move Read 0)).
Proof.
  intros [Base Count]. unfold baseline_values, starts_trip, relay_shifted, relay_with_word,
    relay_with_proof. rewrite !lookup_put_name.
  cbn [move_at displacement direction buffer_word buffer_mem]. rewrite Z.add_0_r.
  cbn -[put lookup load_bytes raw_address]. now repeat split.
Qed.

Lemma baseline_bind e p d i st j to :
  baseline_values e p d i st ->
  baseline_values (put (numbered j) (WPtr (relay_target p d to)) e) p d i st.
Proof.
  unfold baseline_values, starts_trip. rewrite !lookup_put_name. exact (fun H => H).
Qed.

Lemma baseline_check ge f fuel e m p d i st j to tail result :
  baseline_values e p d i st ->
  let q := relay_target p d to in
  raw_address (ptr_addr q) 0 = ptr_addr q ->
  access_res m (ptr_addr q) (ptr_cap q) 8 Write 1 = Some result ->
  step ge (trip_config f fuel e m (relay_check j to :: tail)) =
  match result with
  | RVal _ => Next (trip_config f fuel (put (numbered j) (WPtr q) e) m tail)
  | RTrap why => Done (Trap why)
  | RUnchecked why => Done (Unchecked why)
  end.
Proof.
  intros [[Base _] [Shift _]] q Zero Grant.
  destruct to; unfold q, relay_target in *;
    cbn -[access_res raw_address Z.sub put lookup numbered relay_pointer];
    rewrite ?Base, ?Shift;
    cbn -[access_res raw_address Z.sub put lookup numbered relay_pointer];
    rewrite Z.sub_0_r, Zero, Grant; now destruct result.
Qed.

Lemma baseline_store ge f fuel e st p d i j to tail :
  -2147483648 <= d <= 2147483647 ->
  relay_grant (buffer_mem st) p d -> baseline_values e p d i st ->
  let env := put (numbered j) (WPtr (relay_target p d to)) e in
  let after := move_at (ptr_addr p) st (relay_move d to) in
  step ge (trip_config f fuel env (buffer_mem st) (relay_use (numbered j) :: tail)) =
    Next (trip_config f fuel env (buffer_mem after) tail).
Proof.
  intros Fits Grant [_ [_ Value]] env after.
  destruct (relay_destination _ _ _ to Fits Grant) as (Offset & Zero & Permit).
  unfold env, relay_use.
  cbn -[access_res raw_address store_bytes Z.modulo lookup put numbered relay_target].
  rewrite !lookup_put_name. unfold name_eqb. rewrite term_eqb_refl, Value.
  cbn -[access_res raw_address store_bytes Z.modulo lookup put numbered relay_target].
  now rewrite Zero, Permit, Offset.
Qed.


Lemma baseline_stores ge f fuel e p d i j st ws tail :
  -2147483648 <= d <= 2147483647 ->
  relay_grant (buffer_mem st) p d -> baseline_values e p d i st ->
  let after := move_all (ptr_addr p) st (map (relay_move d) ws) in
  exists later, starts_trip later p i /\
    follows_ir ge (trip_config f fuel e (buffer_mem st) (relay_checks j ws ++ tail))
                  (trip_config f fuel later (buffer_mem after) tail).
Proof.
  intro Fits. revert e j st. induction ws as [|to ws IH]; intros e j st Grant Values.
  - exists e. split; [exact (proj1 Values)|constructor].
  - destruct (relay_destination _ _ _ to Fits Grant) as (Offset & Zero & Permit).
    set (next := move_at (ptr_addr p) st (relay_move d to)).
    assert (Keep : relay_grant (buffer_mem next) p d).
    { eapply same_relay_grant; [|exact Grant]. reflexivity. }
    destruct (IH _ (j+1) next Keep (baseline_bind _ _ _ _ _ j to Values)) as (later & End & Steps).
    exists later. split; [exact End|].
    eapply Further; [exact (baseline_check ge f fuel e _ p d i st j to _ ok Values Zero Permit)|].
    eapply Further; [exact (baseline_store _ _ _ _ _ _ _ _ j to _ Fits Grant Values)|exact Steps].
Qed.


Theorem baseline_effect ge d ws p :
  -2147483648 <= d <= 2147483647 ->
  body_effect ge (baseline_body d ws) p (fun m => relay_grant m p d)
    (fun m => moved_memory (ptr_addr p) m (relay_moves d ws)).
Proof.
  intros Fits fuel e m i Start Grant.
  pose proof (relay_range m p d Grant) as Range.
  pose proof (relay_load_ok _ _ _ Grant) as Load.
  destruct (baseline_stores ge (relay_loop (baseline_body d ws)) fuel _ p d i 1
    (move_at (ptr_addr p) (BufferState m 0) (Move Read 0)) (Derived :: ws) copy_count
    Fits Grant (baseline_start e p d i m Start)) as (later & End & Steps).
  exists later. split; [exact End|]. split.
  - eapply same_relay_grant; [exact (proj1 (moved_metadata _ _ _))|exact Grant].
  - unfold counted_body, baseline_body. rewrite <- app_assoc.
    eapply ir_join; [exact (relay_before_test _ _ _ _ _ _ _ _ _ Start Range Load)|exact Steps].
Qed.
