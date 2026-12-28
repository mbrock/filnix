(** We run a validated sequence of word moves in the listing
    that the allocator and emitter produced. The caller maps
    only the words the function uses. The body can repeat an
    offset or move a word onto part of its own source. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory Validate.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Labels Amd64Procedure Amd64ProcedureFlow
  Amd64ProcedureLoop Amd64LoopAttempt Amd64LoopTrace Amd64Observation
  Amd64AuditDecode Amd64AuditDecodeProof Amd64ReadbackTrace.
From Backend Require Import Regs Amd64AuditWorld Amd64AuditArea
  Amd64AuditEffect Amd64AuditAccess Amd64ReadbackCheck Amd64LocationEntry
  Amd64CursorProgress Amd64EmitReuse Amd64EmitLinear Amd64EmitWalk Amd64PatchCode
  Amd64WordMoves Amd64MovesFuse Amd64MovesCode Amd64MovesIR
  Amd64BufferCaller Amd64BufferImage.
From Backend Require Import Amd64Checks Amd64AuditCheck Amd64AuditABI Amd64AuditABIRun
  Amd64PatchBody Amd64PatchStore Amd64EmitBuffer Amd64BufferEntry Amd64BufferGuard
  Amd64BufferExit Amd64BufferReport Amd64MovesSupport Amd64MovesCertificate
  Amd64MoveWalk Amd64ByteDenial Amd64LocationReporter.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma move_labels ms : symbolic_labels (flat_map move_lines ms) = [].
Proof.
  induction ms as [|[[] d] ms IH]; [reflexivity|exact IH|exact IH].
Qed.

Definition move_start w seed := BufferState (objects w) seed.

Lemma move_start_ir w seed s d ms :
  buffer_mem (move_all (buffer_base w) (move_start w seed) (moves s d ms)) =
  move_after w (moves s d ms).
Proof. reflexivity. Qed.

Definition move_pc n prefix :=
  (after_guard n + List.length (flat_map move_lines prefix))%nat.

Lemma moves_prefix n s d ms w rt hs prefix rest :
  let code := move_listing n (moves s d ms) in
  valid (move_module n s d ms) = Some true -> n <= 2147483647 ->
  well_placed patch_bounds_abi w -> frame_ready 72 w ->
  poll_contract patch_bounds_abi w rt -> payload_image w (objects w) (initial w) ->
  buffer_check n w = Some ok ->
  moves s d ms = prefix ++ rest -> Forall (move_mapped w) prefix ->
  exists tick v seed,
    walk rt hs code 0 5 (initial w) (map (move_event w) prefix) tick (move_pc n prefix) v /\
    move_match w (move_all (buffer_base w) (move_start w seed) prefix) v.
Proof.
  intros code Valid Size Layout Ready Poll Image Grant Split Mapped.
  destruct (moves_bounded _ _ _ _ Valid) as (Lo & All).
  assert (Decision : access_decision (buffer_check n w) = Some true).
  { now rewrite Grant. }
  destruct (buffer_branch n (flat_map move_lines (moves s d ms))
    (move_steps n after_null (moves s d ms)) w rt hs true ltac:(lia)
    (move_labels _) (move_table_checked _ _ _ _ Valid Size) Layout Ready Poll Decision)
    as (k & u & Path & Payload & Frame & Base & _).
  assert (Match : move_match w (move_start w (get_reg S64 R11 u)) u).
  { split; [exact Frame|]. split; [exact Base|]. split.
    - symmetry. apply wrap_small, get_reg_range.
    - exact (image_initial _ _ Image Payload). }
  rewrite Split in All. apply Forall_app in All as (All & _).
  assert (Placed : placed code (after_guard n) (flat_map move_lines prefix)).
  { pose proof (buffer_body_at n (flat_map move_lines (moves s d ms))) as At.
    apply placed_append in At as (At & _).
    rewrite Split, flat_map_app in At.
    unfold code, move_listing. rewrite Split, flat_map_app.
    apply placed_append in At. exact (proj1 At). }
  destruct (walk_moves rt hs code k _ _ _ _ _ _ Placed Layout Grant Size All Mapped Match)
    as (tick & v & Body & Last).
  exists tick,v,(get_reg S64 R11 u). split; [|exact Last].
  exact (walk_join _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path Body).
Qed.


(** ## Execution to either exit

    A successful check and mapped operands suffice for a
    normal return. A denied check reaches the reporter
    without any mapping assumption on object data. *)

Theorem moves_return n s d ms w rt hs :
  let all := moves s d ms in
  let code := move_listing n all in
  valid (move_module n s d ms) = Some true -> n <= 2147483647 ->
  well_placed patch_bounds_abi w -> frame_ready 72 w ->
  poll_contract patch_bounds_abi w rt -> payload_image w (objects w) (initial w) ->
  buffer_check n w = Some ok -> Forall (move_mapped w) all ->
  exists fuel target t tr,
    run_loop fuel rt hs patch_entry code (initial w) = Some (Returned target,t,tr) /\
    restored patch_bounds_abi w target t /\ get_reg S64 RAX t = 0 /\
    payload_image w (move_after w all) t /\
    payload_trace code (initial w) tr = map (move_event w) all.
Proof.
  intros all code Valid Size Layout Ready Poll Image Grant Mapped.
  destruct (moves_prefix n s d ms w rt hs all [] Valid Size Layout Ready Poll Image Grant
    (eq_sym (app_nil_r all)) Mapped) as (tick & v & seed & Path & Frame & _ & _ & After).
  destruct (buffer_return n (flat_map move_lines all) (move_steps n after_null all)
    w rt hs _ _ _ (move_labels _) (move_table_checked _ _ _ _ Valid Size)
    Layout Ready Poll Path Frame)
    as (fuel & target & t & tr & Run & Restored & Status & Bytes & Events).
  exists fuel,target,t,tr. split; [exact Run|]. split; [exact Restored|].
  split; [exact Status|]. split; [|exact Events].
  exact (image_bytes _ _ _ _ After Bytes).
Qed.

Theorem moves_rejected n s d ms w rt hs reason descriptor :
  let code := move_listing n (moves s d ms) in
  valid (move_module n s d ms) = Some true -> n <= 2147483647 ->
  well_placed patch_bounds_abi w -> frame_ready 72 w ->
  poll_contract patch_bounds_abi w rt -> buffer_linked rt n descriptor ->
  buffer_check n w = Some (RTrap reason) ->
  exists fuel t tr,
    run_loop fuel rt hs patch_entry code (initial w) = Some (AccessFailure,t,tr) /\
    byte_report_arguments w descriptor t /\ same_payload w t /\
    payload_trace code (initial w) tr = [].
Proof.
  intros code Valid Size Layout Ready Poll Linked Denied.
  destruct (moves_bounded _ _ _ _ Valid) as (Lo & _).
  exact (buffer_failure_run n (flat_map move_lines (moves s d ms))
    (move_steps n after_null (moves s d ms)) w rt hs reason descriptor
    ltac:(lia) (move_labels _) (move_table_checked _ _ _ _ Valid Size)
    Layout Ready Poll Linked Denied).
Qed.
