(** We prove that lowering preserves the behavior of a family
    of functions that move words within a buffer. The hypothesis
    is validation of the IR and an encodable bound on the size
    of its check. We derive the allocated assembly, an accepted
    certificate and the result of execution.

    We compare the IR memory with every object byte in the
    caller's machine. We also compare the order, addresses,
    widths and directions of the attempted accesses. A missing
    page can stop the machine partway through the sequence. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics Validate.
From Backend Require Import Asm Amd64Word Amd64Machine Amd64Procedure
  Amd64AuditWorld Amd64AuditABI Amd64AuditCheck Amd64ReadbackTrace
  Amd64LocationEntry Amd64LocationReporter Amd64ByteDenial Amd64EmitAttempts
  Amd64PatchCode Amd64WordMoves Amd64MovesCode Amd64MovesCertificate
  Amd64MovesIR Amd64BufferCaller Amd64BufferReport Amd64BufferImage
  Amd64MoveWalk Amd64MovesRun Amd64MovesFault Amd64BufferModule.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition buffer_returned code w rt hs memory events :=
  exists target t tr,
    completes rt hs patch_entry code (initial w) (Returned target) t tr /\
    restored patch_bounds_abi w target t /\ get_reg S64 RAX t = 0 /\
    payload_image w memory t /\
    payload_trace code (initial w) tr = events /\
    ordered_attempts rt hs patch_entry code (initial w) events.

Definition buffer_denied n code w rt hs :=
  forall descriptor, buffer_linked rt n descriptor ->
    exists t tr,
      completes rt hs patch_entry code (initial w) AccessFailure t tr /\
      byte_report_arguments w descriptor t /\ same_payload w t /\
      payload_trace code (initial w) tr = [] /\
      ordered_attempts rt hs patch_entry code (initial w) [].

Definition move_effect n ms code w rt hs memory :=
  (Forall (move_mapped w) ms /\
   buffer_returned code w rt hs memory (map (move_event w) ms)) \/
  exists prefix m, first_missing w ms prefix m /\
    exists v tr, at_missing_move rt hs code w n prefix m v tr.

Definition move_behavior n ms code w rt hs memory result :=
  match result with
  | RetVoid =>
      buffer_check n w = Some ok /\ memory = move_after w ms /\
      (payload_image w (objects w) (initial w) -> move_effect n ms code w rt hs memory)
  | Trap reason =>
      buffer_check n w = Some (RTrap reason) /\ memory = objects w /\
      buffer_denied n code w rt hs
  | _ => False
  end.

Theorem moves_execution n s d ms w rt hs memory result :
  move_bounds n s d ms -> n <= 2147483647 ->
  well_placed patch_bounds_abi w -> poll_contract patch_bounds_abi w rt ->
  frame_ready 72 w ->
  move_run n s d ms (objects w) (buffer_argument w) memory result ->
  move_behavior n (moves s d ms) (move_listing n (moves s d ms)) w rt hs memory result.
Proof.
  intros Valid Size Layout Poll Ready Run.
  apply (moves_observed _ _ _ _ _ _ _ Valid Layout) in Run.
  unfold move_observation in Run.
  destruct (buffer_decision n w Layout) as [Pass|(reason & Trap)].
  - rewrite Pass in Run. destruct Run as [-> ->]. cbn [move_behavior].
    split; [exact Pass|]. split; [reflexivity|]. intro Image.
    destruct (mapped_or_missing w (moves s d ms)) as [Mapped|(prefix & m & Missing)].
    + left. split; [exact Mapped|].
      destruct (moves_return n s d ms w rt hs Valid Size Layout Ready Poll Image Pass Mapped)
        as (fuel & target & t & tr & Loop & Return & Status & Bytes & Events).
      pose proof (run_completes _ _ _ _ _ _ _ _ _ Loop) as Full.
      exists target,t,tr. split; [exact Full|]. split; [exact Return|].
      split; [exact Status|]. split; [exact Bytes|]. split; [exact Events|].
      rewrite <- Events. exact (proj2 (proj2 (proj2 Full))).
    + right. exists prefix,m. split; [exact Missing|].
      exact (moves_fault _ _ _ _ _ _ _ _ _ Valid Size Layout Ready Poll Image Pass Missing).
  - rewrite Trap in Run. destruct Run as [-> ->]. cbn [move_behavior].
    split; [exact Trap|]. split; [reflexivity|]. intros descriptor Linked.
    destruct (moves_rejected n s d ms w rt hs reason descriptor
      Valid Size Layout Ready Poll Linked Trap)
      as (fuel & t & tr & Loop & Args & Same & Events).
    pose proof (run_completes _ _ _ _ _ _ _ _ _ Loop) as Full.
    exists t,tr. split; [exact Full|]. split; [exact Args|]. split; [exact Same|].
    split; [exact Events|]. rewrite <- Events. exact (proj2 (proj2 (proj2 Full))).
Qed.


(** ## The compiler theorem

    Safety applies to every caller that meets the interface.
    The progress claim also needs a mapped frame, the thread
    record and enough stack space. Only a successful check
    needs agreement on the initial object bytes, and only a
    failed check needs the two diagnostic symbols. *)

Definition moves_correspond n s d ms code :=
  forall w rt hs, well_placed patch_bounds_abi w -> poll_contract patch_bounds_abi w rt ->
    exists memory result,
      move_run n s d ms (objects w) (buffer_argument w) memory result /\
      (forall other r,
        move_run n s d ms (objects w) (buffer_argument w) other r ->
        other = memory /\ r = result) /\
      (frame_ready 72 w -> move_behavior n (moves s d ms) code w rt hs memory result).

Theorem moves_lowering n s d ms :
  valid (move_module n s d ms) = Some true -> n <= 2147483647 ->
  let code := move_listing n (moves s d ms) in
  certified_output certify_moves (move_module n s d ms) (move_function n s d ms)
    patch_interface code /\
  moves_correspond n s d ms code.
Proof.
  intros Valid Size code. split; [now apply moves_output|].
  apply moves_bounded in Valid.
  intros w rt hs Layout Poll.
  destruct (moves_terminate _ _ _ _ _ Valid Layout) as (memory & result & Run & Unique).
  exists memory,result. split; [exact Run|]. split; [exact Unique|].
  intro Ready. exact (moves_execution _ _ _ _ _ _ _ _ _ Valid Size Layout Poll Ready Run).
Qed.

Theorem word_moves_lowering md :
  valid md = Some true -> word_moves md ->
  forall f, In (IFunc f) md ->
  exists code, certified_output certify_moves md f patch_interface code /\
    exists n s d ms, md = move_module n s d ms /\ moves_correspond n s d ms code.
Proof.
  intros Valid (n & s & d & ms & Size & ->) f [Member|[]].
  injection Member as <-.
  destruct (moves_lowering _ _ _ _ Valid Size) as (Output & Behavior).
  exists (move_listing n (moves s d ms)). split; [exact Output|].
  now exists n,s,d,ms.
Qed.
