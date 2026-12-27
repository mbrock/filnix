(** We discharge the two remaining proof obligations
    for a procedure that dereferences a freshly loaded
    pointer. At each visit to the header or payload
    we trace both words back to the original lookup.

    The theorem covers every instruction the machine
    can attempt, including one that faults. It also
    explains the second [[check]] when that check
    rejects the pointer. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Machine Amd64Step
  Amd64Checks Amd64Flow Amd64Procedure Amd64Access Amd64Guarded Amd64NativeHeap
  Amd64LoopAttempt Amd64AuditWorld Amd64AuditCheck Amd64AuditEffect
  Amd64AuditShadowLayout Amd64AuditShadowSelect Amd64AuditShadowRoots
  Amd64AuditReadObligations Amd64AuditLoadedGuard Amd64AuditLoadedRead
  Amd64AuditDerefPlan Amd64AuditDerefCheck.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Justifying the two reads

    The procedure table tells us the headers remain
    intact on every visit. The plan identifies a
    particular preceding guard for each read. *)

Definition dereference_reason rt hs entry code a w storage cx p n pc l t :=
  loaded_pair rt hs entry code a w storage (pointer_pc p) n t /\
  ((pc = second_header_pc p /\ fetched_header rt (hs n pc) w l t) \/
   (pc = second_load_pc cx p /\
     fetched_payload rt (hs n pc) w l t (load_width p) (load_destination p) (load_alignment p))).

Theorem dereference_reads rt hs entry code a w storage cx p table :
  well_placed a w -> shadow_layout a w storage ->
  poll_contract a w rt -> shadow_poll w storage rt ->
  dereference_evidence a code entry cx p table ->
  loaded_at rt hs entry code a w storage (pointer_pc p) (second_check_pc p) ->
  read_obligations (second_reads cx p) w rt hs entry code
    (dereference_reason rt hs entry code a w storage cx p).
Proof.
  intros Layout Metadata Contract Poll [Plan Edges Ready] Loaded n pc v l Position Seen At.
  destruct (obligation_row _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Metadata Contract Poll Edges Seen)
    as (pre & Slot & Known & Line).
  pose proof (proj1 (proj1 Known)) as Stable.
  destruct Position as [<-|[<-|[]]].
  - destruct (loaded_header _ _ _ _ _ _ _ _ _ _ _ _ Loaded
                (second_base _ _ _ _ Plan) Seen) as (Pair & Base).
    split; [exact Pair|]. left. split; [reflexivity|].
    exact (fetched_header_sound _ _ _ _ _ _ _ _ _ _ _ _
             Layout Stable Pair Base (second_header_decode _ _ _ _ _ Plan At)).
  - destruct (loaded_payload _ _ _ _ _ _ _ _ _ cx _ Read _ _ _ Loaded
                (second_supported _ _ _ _ Plan) (second_placed _ _ _ _ Plan) Seen)
      as (Pair & Tests).
    split; [exact Pair|]. right. split; [reflexivity|].
    exact (fetched_payload_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
             Layout Stable Pair Tests (second_load_decode _ _ _ _ _ Plan At)).
Qed.

(** ## The guard's decision

    Both outcomes refer to the IR permission of
    the fetched pair. In particular a null lower
    word can never supply an object header to read. *)

Definition second_decision rt hs entry code a w storage cx p :=
  let width := operand_size (load_width p) in
  let al := load_alignment p in
  forall n t, arrives rt hs entry code (initial w) n (second_check_pc p) t ->
    loaded_pair rt hs entry code a w storage (pointer_pc p) n t /\
    exists c pass,
      native_root (objects w) (read_only w) (get_reg S64 RCX t) c /\
      access_decision (access_res (objects w) (get_reg S64 RAX t) c width Read al) =
        Some pass /\
      decides (guard_lines cx None width Read al) t
        (failure_label_aligned cx width Read al) pass.

Theorem dereference_decides rt hs entry code a w storage cx p table :
  well_placed a w -> shadow_layout a w storage ->
  poll_contract a w rt -> shadow_poll w storage rt ->
  dereference_evidence a code entry cx p table ->
  loaded_at rt hs entry code a w storage (pointer_pc p) (second_check_pc p) ->
  second_decision rt hs entry code a w storage cx p.
Proof.
  intros Layout Metadata Contract Poll [Plan Edges Ready] Loaded.
  intros n t Seen.
  destruct (obligation_row _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Metadata Contract Poll Edges Seen)
    as (pre & Slot & Known & Line).
  split; [exact (Loaded _ _ Seen)|].
  exact (loaded_decision _ _ _ _ _ _ _ _ _ _ _ cx _ Read _
    Layout (proj1 (proj1 Known)) Loaded Seen (second_supported _ _ _ _ Plan)).
Qed.

(** ## Every instruction in the procedure

    The procedure can loop and can stop at an
    unmapped access. Whenever it does attempt an
    instruction, the ordinary audit, the shadow
    lookup or the second dereference justifies it.
    Every normal return restores the required registers. *)

Definition dereference_visits rt hs entry code a w storage cx p :=
  let reason := dereference_reason rt hs entry code a w storage cx p in
  lookup_visits rt hs entry code a w storage (pointer_pc p) /\
  second_decision rt hs entry code a w storage cx p /\
  read_obligations (second_reads cx p) w rt hs entry code reason /\
  justified_visits a w storage rt hs entry code reason.

Definition procedure_dereference a code entry cx p :=
  matches_plan code entry cx p /\
  forall w storage rt hs,
    well_placed a w -> shadow_layout a w storage -> shadow_roots w storage ->
    poll_contract a w rt -> shadow_poll w storage rt ->
    dereference_visits rt hs entry code a w storage cx p.

Theorem dereference_safe a code entry cx p table :
  dereference_evidence a code entry cx p table ->
  procedure_dereference a code entry cx p.
Proof.
  intro Evidence. pose proof (checked_plan _ _ _ _ _ _ Evidence) as Plan.
  split; [exact Plan|]. intros w storage rt hs Layout Metadata Roots Contract Poll.
  pose proof (dereference_lookup rt hs _ _ _ _ _ _ _ _
    Layout Metadata Roots Contract Poll Evidence) as Lookup.
  pose proof (dereference_loaded _ _ _ _ _ _ _ _ _ Plan Lookup) as Loaded.
  pose proof (dereference_reads _ _ _ _ _ _ _ _ _ _ Layout Metadata Contract Poll
    Evidence Loaded) as Reads.
  split; [exact Lookup|]. split.
  - exact (dereference_decides _ _ _ _ _ _ _ _ _ _
             Layout Metadata Contract Poll Evidence Loaded).
  - split; [exact Reads|]. exact (discharged_visits _ _ _ _ _ _ _ _ _ _ _
      Layout Metadata Contract Poll (checked_edges _ _ _ _ _ _ Evidence) Reads).
Qed.

Theorem audit_dereference_sound rounds a code entry cx p :
  audit_dereference rounds a code entry cx p = true ->
  procedure_dereference a code entry cx p.
Proof.
  intro Checked. exact (dereference_safe _ _ _ _ _ _ (dereference_checked _ _ _ _ _ _ Checked)).
Qed.
