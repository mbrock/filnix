(** A relay can fail at two different checks.
    We follow the interpreter through the first
    check, the load, and the [[flight]] that adds
    a displacement to the address. We then show
    that the optimized check for the store gives
    the same result as a full write check. *)

From Stdlib Require Import List String Bool ZArith Lia Relations.Relation_Operators.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Coverage Validate.
From Backend Require Import Amd64Word Amd64Memory Amd64ByteIRSteps
  Amd64WordMoves Amd64MovesValid Amd64MovesIR Amd64MovesFuse Amd64CopyLoop Amd64CopyFuse
  Amd64CursorLoopVisits Amd64CopyIRStep Amd64CopyIRCount Amd64CopyEvidence Amd64Relay
  Amd64Access Amd64IR Amd64Overlay Amd64TwinWords Amd64TwinValid Amd64RelayFuse
  Amd64RelayEvidence Amd64CountedIR Amd64RelayPermission.
From Nanofil Require Identity Renew.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition relay_with_proof e p := put (TAtom "chk0") (WPtr p) e.
Definition relay_with_word e p m :=
  put (TAtom "y") (WInt (load_bytes m (ptr_addr p) 8)) (relay_with_proof e p).
Definition relay_shifted e p m d :=
  put (TAtom "a") (WPtr (relay_pointer p d)) (relay_with_word e p m).
Definition relay_ir_ready e p m d :=
  put (TAtom "chk1") (WPtr (relay_pointer p d)) (relay_shifted e p m d).

Lemma relay_check_step ge f fuel e m p i d tail result :
  starts_trip e p i -> 0 <= ptr_addr p < 2 ^ 64 ->
  relay_read_result m p = Some result ->
  step ge (trip_config f fuel e m (relay_load d ++ tail)) =
  match result with
  | RVal _ => Next (trip_config f fuel (relay_with_proof e p) m (tl (relay_load d) ++ tail))
  | RTrap why => Done (Trap why)
  | RUnchecked why => Done (Unchecked why)
  end.
Proof.
  intros [Base _] Range Grant. unfold relay_read_result in Grant.
  cbn -[access_res raw_address Z.sub put lookup].
  rewrite Base. cbn -[access_res raw_address Z.sub put lookup].
  rewrite Z.sub_0_r, relay_zero by exact Range. rewrite Grant. now destruct result.
Qed.

Lemma relay_load_step ge f fuel e m p d tail :
  0 <= ptr_addr p < 2 ^ 64 -> relay_read_result m p = Some ok ->
  step ge (trip_config f fuel (relay_with_proof e p) m (tl (relay_load d) ++ tail)) =
    Next (trip_config f fuel (relay_with_word e p m) m (flight d :: tail)).
Proof.
  intros Range Grant. unfold relay_read_result in Grant.
  unfold relay_with_proof, relay_with_word. cbn -[access_res raw_address load_bytes Z.modulo lookup put].
  rewrite lookup_put_name. cbn -[access_res raw_address load_bytes Z.modulo lookup put].
  unfold int_load_res. now rewrite (relay_zero p Range), Grant.
Qed.

Lemma relay_flight_step ge f fuel e m p i d tail :
  starts_trip e p i ->
  step ge (trip_config f fuel (relay_with_word e p m) m (flight d :: tail)) =
    Next (trip_config f fuel (relay_shifted e p m d) m tail).
Proof.
  intros [Base _]. unfold relay_shifted, relay_with_word, relay_with_proof.
  cbn -[Z.modulo Z.add load_bytes lookup put]. rewrite !lookup_put_name.
  cbn -[Z.modulo Z.add load_bytes lookup put]. rewrite Base.
  cbn -[Z.modulo Z.add load_bytes lookup put].

  rewrite <- Z.add_mod by lia. reflexivity.
Qed.

Lemma relay_before_test ge f fuel e m p i d tail :
  starts_trip e p i -> 0 <= ptr_addr p < 2 ^ 64 -> relay_read_result m p = Some ok ->
  follows_ir ge (trip_config f fuel e m (relay_load d ++ tail))
    (trip_config f fuel (relay_shifted e p m d) m tail).
Proof.
  intros Start Range Grant.
  eapply Further; [exact (relay_check_step _ _ _ _ _ _ _ _ _ _ Start Range Grant)|].
  eapply Further; [exact (relay_load_step _ _ _ _ _ _ _ _ Range Grant)|].
  eapply Further; [exact (relay_flight_step _ _ _ _ _ _ _ _ _ Start)|constructor].
Qed.

(** ## The write check

    A zero displacement reuses both bounds
    and still checks whether the object is
    writable. A nonzero displacement tests
    the bound that the first check could not
    establish. *)

Lemma relay_write_check ge f fuel e m p d tail result :
  0 <= ptr_addr p < 2 ^ 64 -> relay_read_result m p = Some ok ->
  prior_access (relay_side d) m (raw_address (ptr_addr p) d) (ptr_cap p) 8 ->
  relay_write_result m p d = Some result ->
  step ge (trip_config f fuel (relay_shifted e p m d) m (relay_proof d :: tail)) =
  match result with
  | RVal _ => Next (trip_config f fuel (relay_ir_ready e p m d) m tail)
  | RTrap why => Done (Trap why)
  | RUnchecked why => Done (Unchecked why)
  end.
Proof.
  intros Range Load Prior WriteOk.
  unfold relay_side in Prior. unfold relay_proof. destruct (d =? 0) eqn:Zero.
  - apply Z.eqb_eq in Zero. subst d. unfold relay_write_result in WriteOk.
    rewrite relay_zero in WriteOk by exact Range.
    pose proof (renew_relay m p result Load WriteOk) as Renew.
    unfold relay_ir_ready, relay_shifted, relay_with_word, relay_with_proof, relay_pointer.
    rewrite relay_zero by exact Range. destruct p as [addr c]. cbn [ptr_addr ptr_cap] in *.
    cbn [step trip_config c_frame c_mem fr_at fr_env fr_locals fr_doomed inst_step op_arg_classes
      map2_option value_x]. rewrite !lookup_put_name.
    cbn -[put lookup access_res load_bytes raw_address Z.sub cap_eqb].
    rewrite Renew.cap_eqb_refl, Z.sub_0_r.

    unfold raw_address. rewrite Z.add_0_r, (Z.mod_small _ _ Range), WriteOk.
    cbn beta iota. rewrite Renew. now destruct result.
  - set (env := relay_shifted e p m d).
    assert (Inputs : test_inputs env (TAtom "a") (TAtom "chk0") (Some (other_bound d))
      (raw_address (ptr_addr p) d) (ptr_cap p)).
    { unfold test_inputs, env, relay_shifted, relay_with_word, relay_with_proof.
      split; [now rewrite lookup_put_name|]. exists (ptr_addr p).
      rewrite !lookup_put_name. now destruct p. }
    exact (test_step ge (trip_config f fuel e m tail) (TAtom "loop") tail copy_branch env m
      (TAtom "a") (TAtom "chk1") (TAtom "chk0") (Some (other_bound d))
      (raw_address (ptr_addr p) d) (ptr_cap p) 8 Write 1 result Inputs
      (relay_word p d) ltac:(lia) Prior WriteOk).
Qed.


(** ## The raw stores

    Both checked pointers remain in the environment.
    Each store uses the word read at the beginning
    of this trip, even if an earlier store has
    already overwritten some of those bytes. *)

Definition relay_values e p d st :=
  lookup (TAtom "y") e = Some (WInt (buffer_word st)) /\
  forall to, lookup (twin_name to) e = Some (WPtr (relay_target p d to)).

Lemma relay_bindings e p m d i :
  starts_trip e p i ->
  let env := relay_ir_ready e p m d in
  starts_trip env p i /\
  relay_values env p d (move_at (ptr_addr p) (BufferState m 0) (Move Read 0)).
Proof.
  intros [Base Count] env.
  unfold env, relay_ir_ready, relay_shifted, relay_with_word, relay_with_proof.
  split.
  - unfold starts_trip. rewrite !lookup_put_name. cbn -[put lookup load_bytes].
    now split.
  - split.
    + rewrite !lookup_put_name. cbn [move_at displacement direction buffer_word buffer_mem].
      now rewrite Z.add_0_r.
    + intros []; cbn [twin_name]; now rewrite !lookup_put_name.
Qed.

Lemma relay_store_step ge f fuel e p d st to tail :
  -2147483648 <= d <= 2147483647 ->
  relay_grant (buffer_mem st) p d -> relay_values e p d st ->
  let after := move_at (ptr_addr p) st (relay_move d to) in
  step ge (trip_config f fuel e (buffer_mem st) (relay_write to :: tail)) =
    Next (trip_config f fuel e (buffer_mem after) tail).
Proof.
  intros Fits Grant [Value Ptr] after.
  destruct (relay_destination _ _ _ to Fits Grant) as (Offset & Zero & Permit).
  unfold relay_write, relay_use.
  cbn -[access_res raw_address store_bytes Z.modulo lookup put twin_name].
  rewrite Value, Ptr. cbn -[access_res raw_address store_bytes Z.modulo lookup put relay_target].
  now rewrite Zero, Permit, Offset.
Qed.


Lemma relay_stores_step ge f fuel e p d st ws tail :
  -2147483648 <= d <= 2147483647 ->
  relay_grant (buffer_mem st) p d -> relay_values e p d st ->
  let after := move_all (ptr_addr p) st (map (relay_move d) ws) in
  follows_ir ge (trip_config f fuel e (buffer_mem st) (map relay_write ws ++ tail))
                (trip_config f fuel e (buffer_mem after) tail).
Proof.
  intro Fits. revert st. induction ws as [|to ws IH]; intros st Grant Values.
  - constructor.
  - eapply Further; [exact (relay_store_step _ _ _ _ _ _ _ _ _ Fits Grant Values)|].
    apply (IH (move_at (ptr_addr p) st (relay_move d to))); [|exact Values].
    eapply same_relay_grant; [|exact Grant]. reflexivity.
Qed.

Theorem relay_effect_step ge d ws p :
  -2147483648 <= d <= 2147483647 -> valid (relay_module d ws) = Some true ->
  body_effect ge (relay_body d ws) p (fun m => relay_grant m p d)
    (fun m => moved_memory (ptr_addr p) m (relay_moves d ws)).
Proof.
  intros Fits Valid fuel e m i Start Grant.
  pose proof (relay_range m p d Grant) as Range.
  pose proof (relay_load_ok _ _ _ Grant) as Load.
  pose proof (relay_prior m p d Range (relay_small _ _ _ Grant) (relay_empty _ _ _ Grant)
    Load (relay_justified _ _ Fits Valid)) as Prior.
  destruct (relay_bindings e p m d i Start) as [Known Values].
  exists (relay_ir_ready e p m d). split; [exact Known|]. split.
  - eapply same_relay_grant; [exact (proj1 (moved_metadata _ _ _))|exact Grant].
  - unfold counted_body, relay_body. rewrite <- app_assoc.
    eapply ir_join; [exact (relay_before_test _ _ _ _ _ _ _ _ _ Start Range Load)|].
    eapply Further; [exact (relay_write_check _ _ _ _ _ _ _ _ _ Range Load Prior
      (relay_store_ok _ _ _ Grant))|].
    exact (relay_stores_step ge _ _ _ _ _
      (move_at (ptr_addr p) (BufferState m 0) (Move Read 0)) (Derived :: ws) copy_count
      Fits Grant Values).
Qed.
