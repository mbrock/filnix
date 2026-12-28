(** The allocated copy loop makes the same decisions
    about access and termination as the validated IR.
    A successful call attempts exactly the moves in
    the loop body, in order, for each trip. If a
    word lacks storage the trace identifies the first
    attempt that could not finish.

    The caller supplies a frame and the linker resolves
    the symbols used along the path. On a returning
    path with several trips, the poll helper must
    return when called. Comparing final bytes also
    requires agreement on initial bytes and a helper
    that leaves the object data alone. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics Validate.
From Backend Require Import Asm Amd64Word Amd64Machine Amd64Procedure
  Amd64AuditWorld Amd64AuditABI Amd64AuditCheck Amd64ReadbackTrace
  Amd64LocationEntry Amd64EmitAttempts Amd64BufferModule
  Amd64WordMoves Amd64BufferCaller Amd64MoveRegisters Amd64MovesFault
  Amd64CopyLoop Amd64CopyEvidence Amd64CopyCode Amd64CopyCertificate
  Amd64CursorLoopVisits Amd64CopyCaller Amd64CopyPositions Amd64CopyStart
  Amd64CopyDenied Amd64CopyFault Amd64CopyPoll Amd64CopyTrips.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition copy_effect ms code w rt hs memory :=
  (Forall (move_mapped w) ms /\
   (((1 < copy_trips w)%nat -> copy_resumes w rt) ->
     copy_returned code w rt hs memory (copy_events w ms (copy_trips w)))) \/
  exists prefix m, first_missing w ms prefix m /\
    exists v tr, copy_fault code w rt hs prefix m v tr.

Definition copy_behavior n ms code w rt hs memory result :=
  match result with
  | RetVoid =>
      buffer_check n w = Some ok /\ memory = copy_after w ms /\
      copy_effect ms code w rt hs memory
  | Trap reason =>
      buffer_check n w = Some (RTrap reason) /\ memory = objects w /\
      copy_denied n code w rt hs
  | _ => False
  end.

Theorem copy_execution n s d ms w rt hs fuel memory result :
  let body := moves s d ms in
  valid (loop_module n s d ms) = Some true -> n <= 2147483647 ->
  well_placed copy_bounds w -> poll_contract copy_bounds w rt ->
  frame_ready 88 w -> copy_linked rt -> trips_left (copy_input w) + 2 <= fuel ->
  copy_run n s d ms w fuel memory result ->
  copy_behavior n body (copy_listing n body) w rt hs memory result.
Proof.
  intros body Valid Size Layout Poll Ready Linked Enough Run.
  pose proof (prepare_copy _ _ _ _ _ _ Valid Size Layout Ready Poll) as Checked.
  pose proof (proj2 (copy_bounded _ _ _ _ Valid)) as All.
  apply (copy_observed _ _ _ _ _ _ _ _ Valid Layout Enough) in Run.
  unfold copy_observation in Run.
  destruct (buffer_decision n w (copy_frame_fits _ Layout)) as [Pass|[reason Denied]].
  - rewrite Pass in Run. destruct Run as [-> ->]. cbn [copy_behavior].
    split; [exact Pass|]. split; [reflexivity|].
    destruct (mapped_or_missing w body) as [Mapped|(prefix & m & Missing)].
    + left. split; [exact Mapped|].
      exact (run_copy_mapped _ _ _ _ _ _ hs Checked Linked Pass All Mapped).
    + right. exists prefix,m. split; [exact Missing|].
      exact (run_copy_fault _ _ _ _ _ _ hs _ _ Checked Linked Pass All Missing).
  - rewrite Denied in Run. destruct Run as [-> ->]. cbn [copy_behavior].
    split; [exact Denied|]. split; [reflexivity|].
    exact (run_copy_denied _ _ _ _ hs _ Checked Linked Denied).
Qed.

(** ## The compiler theorem

    We start from a module and a successful IR
    validation. The same assembly listing must
    both pass the safety checker and implement
    the observed behavior for every caller. *)

Definition copy_corresponds n s d ms code :=
  forall w rt hs, well_placed copy_bounds w -> poll_contract copy_bounds w rt ->
    exists memory result,
      (forall fuel, trips_left (copy_input w) + 2 <= fuel ->
        forall other r, copy_run n s d ms w fuel other r <->
          other = memory /\ r = result) /\
      (frame_ready 88 w -> copy_linked rt ->
        copy_behavior n (moves s d ms) code w rt hs memory result).

Theorem copy_lowering n s d ms :
  valid (loop_module n s d ms) = Some true -> n <= 2147483647 ->
  let code := copy_listing n (moves s d ms) in
  certified_output certify_copy_loop (loop_module n s d ms) (copy_loop n s d ms)
    copy_interface code /\
  copy_corresponds n s d ms code.
Proof.
  intros Valid Size code. split; [now apply copy_output|].
  intros w rt hs Layout Poll.
  set (minimum := trips_left (copy_input w) + 2).
  destruct (copy_terminates _ _ _ _ _ minimum Valid Layout (Z.le_refl _))
    as (memory & result & Run & Unique).
  exists memory,result. split.
  - intros fuel Enough other r.
    rewrite (copy_observed _ _ _ _ _ _ _ _ Valid Layout Enough).
    rewrite <- (copy_observed _ _ _ _ _ minimum _ _ Valid Layout (Z.le_refl _)).
    split; [apply Unique|]. now intros [-> ->].
  - intros Ready Linked.
    exact (copy_execution _ _ _ _ _ _ hs _ _ _ Valid Size Layout Poll
      Ready Linked (Z.le_refl _) Run).
Qed.

Theorem copy_loops_lowering md :
  valid md = Some true -> copy_loops md ->
  forall f, In (IFunc f) md ->
  exists code, certified_output certify_copy_loop md f copy_interface code /\
    exists n s d ms, md = loop_module n s d ms /\ copy_corresponds n s d ms code.
Proof.
  intros Valid (n & s & d & ms & Size & ->) f [Member|[]].
  injection Member as <-.
  destruct (copy_lowering _ _ _ _ Valid Size) as (Output & Behavior).
  exists (copy_listing n (moves s d ms)). split; [exact Output|].
  exists n,s,d,ms. exact (conj eq_refl Behavior).
Qed.
