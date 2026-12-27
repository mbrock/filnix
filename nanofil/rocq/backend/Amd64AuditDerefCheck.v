(** We combine the two-step dereference plan with
    a table of facts for the rest of the procedure.
    The table must justify a primary pointer read
    with the same root as the shadow lookup.

    We then follow the two words into the second
    [[check]]. Every visit there must have come
    from that load, even in a loop. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Machine Amd64Step
  Amd64Procedure Amd64LoopAttempt Amd64PointerReadAttemptState
  Amd64AuditWorld Amd64AuditClaims Amd64AuditCheck Amd64AuditControl
  Amd64AuditShadowSpan Amd64AuditShadowLayout Amd64AuditShadowSelect
  Amd64AuditShadowRoots Amd64AuditShadowCalls Amd64AuditPointerSpill
  Amd64AuditReadObligations Amd64AuditLoadedGuard Amd64AuditDerefPlan.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The procedure and the plan

    Only two positions require additional proofs.
    The first reads the new object's upper bound.
    The second uses its payload after the guard. *)

Definition dereference_table rounds a code entry cx p :=
  obligation_table rounds (second_reads cx p) a code entry cx.

Definition audit_dereference rounds a code entry cx p :=
  let table := dereference_table rounds a code entry cx p in
  check_plan code entry cx p &&
  check_read_edges (second_reads cx p) a code entry cx table &&
  required_row table (pointer_pc p) shadow_ready.

Record dereference_evidence a code entry cx p table : Prop := {
  checked_plan : matches_plan code entry cx p;
  checked_edges : check_read_edges (second_reads cx p) a code entry cx table = true;
  checked_pointer : required_row table (pointer_pc p) shadow_ready = true
}.

Lemma dereference_checked rounds a code entry cx p :
  audit_dereference rounds a code entry cx p = true ->
  dereference_evidence a code entry cx p (dereference_table rounds a code entry cx p).
Proof.
  unfold audit_dereference. cbv zeta.
  rewrite !andb_true_iff. intros ((Plan & Edges) & Test).
  exact (Build_dereference_evidence _ _ _ _ _ _ (check_plan_sound _ _ _ _ Plan) Edges Test).
Qed.

(** ## The pointer about to be read

    We recover the slot that holds the lower word
    and the object that grants access to the primary
    word. These facts apply before the machine tests
    the mapping of that primary word. *)

Definition lookup_visits rt hs entry code a w storage source :=
  forall n v, arrives rt hs entry code (initial w) n source v ->
    primary_attempt rt (hs n source) a w v /\ fetched_lower a w storage v.

Theorem dereference_lookup rt hs entry code a w storage cx p table :
  well_placed a w -> shadow_layout a w storage -> shadow_roots w storage ->
  poll_contract a w rt -> shadow_poll w storage rt ->
  dereference_evidence a code entry cx p table ->
  lookup_visits rt hs entry code a w storage (pointer_pc p).
Proof.
  intros Layout Metadata Roots Contract Poll [Plan Edges Test] n v Seen.
  destruct (obligation_row_test _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Layout Metadata Contract Poll Edges Test Seen) as (k & Known & Ready).
  split.
  - exact (primary_step _ _ _ _ _ _ Layout (proj1 Known) Ready).
  - exact (fetched_arrival _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
             Layout Metadata Roots Known Ready
             (lookup_placed _ _ _ _ Plan) (lookup_entry _ _ _ _ Plan) Seen).
Qed.

(** ## The input of the next check

    We compare the position of the visit with the
    length of the decoded move sequence. A spill
    and a direct transfer both recover the address
    and lower word of an earlier lookup. *)

Lemma transferred_arrival rt hs entry code s cx p n t :
  matches_plan code entry cx p ->
  arrives rt hs entry code s n (second_check_pc p) t ->
  exists k v, k < n /\ arrives rt hs entry code s k (pointer_pc p) v /\
    transferred_pointer v t.
Proof.
  intros Plan Seen. pose proof (lookup_moves _ _ _ _ Plan) as Moves.
  pose proof (lookup_register _ _ _ _ Plan) as Home.
  unfold second_check_pc, pointer_moves in Seen. unfold pointer_moves in Moves.
  unfold home_ok in Home. destruct (spill_home p) as [[r d]|].
  - rewrite negb_true_iff, orb_false_iff in Home. destruct Home as (Lower & Frame).
    assert (First : r <> RCX) by (intros ->; now rewrite gpr_eqb_refl in Lower).
    assert (Second : r <> RBP) by (intros ->; now rewrite gpr_eqb_refl in Frame).
    destruct (spilled_pointer_arrival _ _ _ _ _ _ _ _ _ _ First Second Moves Seen)
      as (k & v & Earlier & Start & Loaded).
    exists k,v. split; [lia|now split].
  - destruct (finish_pointer_arrival _ _ _ _ _ _ _ _ Moves Seen)
      as (k & v & Earlier & Start & Loaded).
    exists k,v. split; [lia|now split].
Qed.

Theorem dereference_loaded rt hs entry code a w storage cx p :
  matches_plan code entry cx p ->
  lookup_visits rt hs entry code a w storage (pointer_pc p) ->
  loaded_at rt hs entry code a w storage (pointer_pc p) (second_check_pc p).
Proof.
  intros Plan Lookup n t Seen.
  destruct (transferred_arrival _ _ _ _ _ _ _ _ _ Plan Seen)
    as (k & v & Earlier & Start & Loaded).
  exists k,v. exact (conj Earlier (conj Start (conj (proj2 (Lookup _ _ Start)) Loaded))).
Qed.
