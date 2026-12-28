(** We let the allocation checker use the ranges that
    the [[validator]] combined for a reused access. A
    range may depend on the result of a particular
    allocation call. We keep that call in the history
    of every visit that uses the result. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Layout Amd64Word Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt
  Amd64AuditWorld Amd64AuditClaims Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditCheck Amd64AuditControl Amd64AuditABI Amd64AuditAlloc
  Amd64AuditAllocCall Amd64AuditAllocStep Amd64CursorRules Amd64CursorRoot.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The new object

    An allocation creates a world in which the logical
    register [%rax] names the payload base. The allocator
    discards old aliases of this name. We never consult
    it as an object root in the original world. *)

Definition after_result rules pc row :=
  if has_result row then
    AllocationRow true (root_supplement RAX rules pc (allocation_facts row))
  else row.

Definition result_transfer rules a code cx pc row :=
  allocation_transfer a code cx pc (after_result rules pc row).

Lemma after_result_sound rt hs entry code a w tick row v rules pc :
  well_placed a w -> poll_contract a w rt -> allocation_contract a w rt ->
  ~ In RAX (root_registers a) -> Forall rule_ok rules ->
  allocation_holds rt hs entry code a w tick row v ->
  allocation_holds rt hs entry code a w tick (after_result rules pc row) v.
Proof.
  intros Layout Poll Handler Free Rules Holds.
  unfold after_result. destruct (has_result row) eqn:Used; [|exact Holds].
  destruct Holds as (event & Phase & Past & Known).
  rewrite Used in Phase, Known. rewrite Phase in Known.
  exists event. split; [exact Phase|]. split; [exact Past|].
  cbn [has_result allocation_facts]. rewrite Phase.
  pose proof (proj1 (phase_layout _ _ _ _ _ _ _ _ Layout Poll Handler Free Past)) as Placed.
  exact (root_supplement_sound _ _ _ _ _ _ _ Placed Known Rules).
Qed.

(** ## Reaching a row

    The time index orders the helper call and the access.
    The table records the phase at each point, but two
    paths to a point can carry different allocations.
    We keep the witness for the path that ran. *)

Definition result_table rules a code entry cx :=
  check_control code entry allocation_start_row allocation_weaker
    (result_transfer rules a code cx).

Definition result_rows rounds rules a code entry cx :=
  infer_table rounds code entry allocation_start_row allocation_weaker
    (result_transfer rules a code cx) allocation_common.

Definition check_results rounds rules a code entry cx :=
  negb (existsb (gpr_eqb RAX) (root_registers a)) &&
  result_table rules a code entry cx (result_rows rounds rules a code entry cx).

Lemma results_checked rounds rules a code entry cx :
  check_results rounds rules a code entry cx = true ->
  ~ In RAX (root_registers a) /\
  result_table rules a code entry cx (result_rows rounds rules a code entry cx) = true.
Proof.
  unfold check_results. rewrite andb_true_iff, negb_true_iff.
  intros [Free Good]. split; [|exact Good]. intro InUse.
  assert (existsb (gpr_eqb RAX) (root_registers a) = true).
  { apply existsb_exists. exists RAX. now split. }
  congruence.
Qed.

Theorem result_reached rt hs entry code a w cx table rules :
  well_placed a w -> poll_contract a w rt -> allocation_contract a w rt ->
  ~ In RAX (root_registers a) -> Forall rule_ok rules ->
  result_table rules a code entry cx table = true ->
  forall tick pc v, arrives rt hs entry code (initial w) tick pc v ->
  exists row, nth_error table pc = Some (Some row) /\
    allocation_holds rt hs entry code a w tick row v /\
    certified_line code allocation_weaker (result_transfer rules a code cx) table pc row = true.
Proof.
  intros Layout Poll Handler Free Rules Checked.
  assert (Enter : forall tick row pc v,
    allocation_holds rt hs entry code a w tick row v ->
    checked_edge allocation_weaker table row (Some pc) = true ->
    exists pre, nth_error table pc = Some (Some pre) /\
      allocation_holds rt hs entry code a w tick pre v /\
      certified_line code allocation_weaker (result_transfer rules a code cx) table pc pre = true).
  { intros tick row pc v Valid Edge.
    destruct (edge_accepted _ _ _ _ Edge) as (pre & Slot & Fits).
    exists pre. split; [exact Slot|]. split; [eapply allocation_weaker_sound; eassumption|].
    exact (certified_at _ _ _ _ _ _ _ _ Checked Slot). }
  intros tick pc v Visit. induction Visit as
    [pc Entry|tick pc u name Seen IH At|tick pc u name suffix args dst t next Seen IH At Step Next].
  - apply (Enter _ allocation_start_row).
    + exists None. split; [reflexivity|]. split; [exact I|apply starts_sound].
    + unfold result_table, check_control in Checked.
      rewrite Entry, !andb_true_iff in Checked. exact (proj2 (proj1 Checked)).
  - destruct IH as (row & _ & Holds & Certified). apply (Enter _ row); [exact Holds|].
    exact (certified_label _ _ _ _ _ _ _ Certified At).
  - destruct IH as (row & _ & Holds & Certified).
    destruct (certified_instruction _ _ _ _ _ _ _ _ _ Certified At)
      as (op & post & Decode & Accepted & Edges).
    pose proof (after_result_sound _ _ _ _ _ _ _ _ _ _ pc Layout Poll Handler Free Rules Holds)
      as More.
    destruct (allocation_accepted _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Poll Handler Free
      Seen More Accepted) as (event & Past & Known & Reason).
    rewrite (audit_decode_sound rt _ _ _ _ Decode) in Step.
    apply (Enter _ post).
    + eapply allocation_after; eassumption.
    + rewrite <- Next. apply Edges. exact (continues_to _ _ _ _ _ _ Step).
Qed.
