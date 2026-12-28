(** We start at the actual entry of the procedure that
    spills both words of the input pointer. The prologue
    allocates the larger frame. The first block reloads
    the pointer and branches on the same permission
    decision as the IR. *)

From Stdlib Require Import List ZArith.
From Backend Require Import Amd64Word Amd64Machine Amd64Checks Amd64LoopAttempt
  Amd64AuditWorld Amd64AuditDecodedRange Amd64AuditCheck
  Amd64LocationSpills Amd64LocationDecision Amd64LocationEntry
  Amd64ByteFamily Amd64ByteCertificate Amd64PressureFamily
  Amd64PressureLocations Amd64PressureCertificate Amd64PressurePath.
Local Open Scope Z_scope.

Theorem spilled_guard_reached n d w rt hs :
  0 <= d < 8 -> well_placed pressure_bounds w -> poll_contract pressure_bounds w rt ->
  spilled_ready w ->
  exists tick v, arrives rt hs byte_entry (spilled_code n d) (initial w) tick 29 v.
Proof.
  intros Range Layout Poll Ready.
  destruct (spilled_start (choose_store n) _ Range)
    as (_ & Entry & Decode & Rows & _).
  destruct (enter_frame_runs _ _ rt hs 5 Layout Ready ltac:(vm_compute; congruence))
    as (v & Path & _).
  pose proof (ArriveEntry rt hs _ _ (initial w) _ Entry) as Start.
  pose proof (decoded_progress _ _ _ _ _ _ _ _ _ _ (decoded_range_at _ _ _ Decode)
    Start Path) as Saved.
  exact (spilled_segments n d w rt hs 5 10 29 v Range Layout Poll Ready Saved Rows).
Qed.

(** We give the code an explicit name while following
    the branch. This lets the kernel check the equality
    with the template once, without reducing the register
    allocator when it checks an arrival. *)

Local Lemma branch_for_form form d code w rt hs pass k u :
  code = spilled_template form d ->
  fits_store form = true -> 0 <= d < 8 -> well_placed pressure_bounds w ->
  access_decision (argument_result w) = Some pass -> intact pressure_bounds w u ->
  get_reg S64 RAX u = get_reg S64 RDX (initial w) ->
  get_reg S64 RCX u = get_reg S64 RCX (initial w) ->
  arrives rt hs byte_entry code (initial w) k 29 u ->
  exists tick v, arrives rt hs byte_entry code (initial w) tick
    (if pass then spilled_store_pc form else spilled_failure_pc form d) v.
Proof.
  intros -> Fits Range Layout Answer Intact Addr Lower Seen.
  assert (Position : forall f, literal_store_pc f 40 = spilled_store_pc f)
    by (intros [i|i]; reflexivity).
  destruct (spilled_start form d Range) as (_ & _ & _ & _ & Guard & Label).
  destruct (branch_to_literal form (spilled_template form d) 29
    (spilled_failure_pc form d) (spilled_store_pc form) w rt hs k u Fits
    (spilled_position form d) (Position _) Guard Label Seen
    (argument_guard pressure_bounds _ _ (or_introl eq_refl) Layout Intact Addr Lower))
    as (b & tick & v & Decision & _ & At).
  rewrite Answer in Decision. injection Decision as <-. now exists tick,v.
Qed.

Theorem spilled_branch n d w rt hs pass :
  0 <= d < 8 -> well_placed pressure_bounds w -> poll_contract pressure_bounds w rt ->
  spilled_ready w -> access_decision (argument_result w) = Some pass ->
  exists tick v, arrives rt hs byte_entry (spilled_code n d) (initial w) tick
    (if pass then spilled_store_pc (choose_store n) else spilled_failure_pc (choose_store n) d) v.
Proof.
  intros Range Layout Poll Ready Answer.
  destruct (spilled_guard_reached n d w rt hs Range Layout Poll Ready) as (k & u & Seen).
  destruct (spilled_guard_inputs n d w rt hs k u Range Layout Poll Seen)
    as (Addr & Lower & _).
  pose proof (proj1 (spilled_abi _ _ Range _ _ _ Layout Poll _ _ _ Seen)) as Intact.
  refine (branch_for_form (choose_store n) d (spilled_code n d) w rt hs pass k u _
    (store_fits n) Range Layout Answer Intact Addr Lower Seen).
  unfold spilled_code. reflexivity.
Qed.
