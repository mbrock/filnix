(** We prove what the allocated relay loop does
    for each possible outcome of the IR checks.
    It can reject the source before loading or
    reject the destination after loading. If it
    accepts both words, each trip reads the
    current source and writes that value at
    every destination in turn.

    An unmapped operand can prevent the machine
    from reaching the next check or finishing
    the trip. The proof identifies the first
    blocked operation and all earlier accesses. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics Validate.
From Backend Require Import Asm Amd64Word Amd64Machine Amd64Step Amd64Procedure
  Amd64AuditWorld Amd64AuditABI Amd64AuditCheck Amd64ReadbackTrace
  Amd64LocationEntry Amd64EmitAttempts Amd64BufferModule
  Amd64WordMoves Amd64BufferCaller Amd64BufferImage Amd64MoveRegisters Amd64MovesFault
  Amd64CopyCode Amd64CursorLoopVisits Amd64CopyCaller Amd64CopyStart Amd64CopyTrips
  Amd64Relay Amd64RelayFinal Amd64RelayFuse Amd64RelayLayout Amd64RelayCode
  Amd64RelayCertificate Amd64RelayPermission Amd64RelayIR Amd64RelayCaller
  Amd64RelayPositions Amd64RelayPrepared Amd64RelayData Amd64RelayTrips Amd64RelayFault Amd64RelayDenied.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition relay_code inline d ws := relay_listing inline d (relay_side d) ws.

Definition source_mapped w := accessible S64 (move_address w relay_fetch) (initial w).
Definition target_mapped w d := accessible S64 (move_address w (relay_send d)) (initial w).

Definition relay_behavior d ws code w rt hs (path : option (rights * reason)) :=
  let ms := relay_moves d ws in
  let inline := relay_inline d ws in
  let missing := relay_fault code w rt hs 37 [] relay_fetch in
  match path with
  | Some (Read,_) => relay_denied code w rt hs d Read
  | Some (Write,_) =>
      if source_mapped w then relay_denied code w rt hs d Write else missing
  | None =>
      if source_mapped w then
        if target_mapped w d then
          Forall (move_mapped w) ms /\
          (((1 < copy_trips w)%nat -> relay_resumes w rt) ->
            relay_returned code w rt hs (copy_after w ms) (copy_events w ms (copy_trips w)))
        else relay_fault code w rt hs (send_pc inline (relay_side d)) [relay_fetch] (relay_send d)
      else missing
  end.

Theorem relay_execution d ws w rt hs path :
  let inline := relay_inline d ws in
  checked_relay inline d (relay_side d) ws w rt -> copy_linked rt ->
  relay_input_path d w path ->
  relay_behavior d ws (relay_code inline d ws) w rt hs path.
Proof.
  intros inline Checked Linked Path.
  unfold relay_input_path in Path. destruct Path as [why Denied|why Load Denied|Load Store].
  - exact (run_relay_read_denied _ _ _ _ _ _ hs why Checked Linked Denied).
  - unfold relay_behavior. destruct (source_mapped w) eqn:Source.
    + exact (run_relay_write_denied _ _ _ _ _ _ hs why Checked Linked Load Source Denied).
    + exact (relay_load_fault _ _ _ _ _ _ hs Checked Linked Load Source).
  - pose proof (relay_granted w d (relay_objects _ _ _ _ _ _ Checked) Load Store) as Grant.
    unfold relay_behavior. destruct (source_mapped w) eqn:Source.
    + destruct (target_mapped w d) eqn:Target.
      * split; [exact (relay_mapped w d ws Source Target)|].
        exact (run_relay_mapped _ _ _ _ _ _ hs Checked Linked Grant Source Target).
      * exact (relay_store_fault _ _ _ _ _ _ hs Checked Linked Grant Source Target).
    + exact (relay_load_fault _ _ _ _ _ _ hs Checked Linked Load Source).
Qed.

(** ## From validation to execution

    The interpreter's answer is unique at
    every sufficient fuel budget. The native
    statement uses the same path and the same
    memory transformation. Only the execution
    part requires a usable stack frame and a
    link to the function's origin record. *)

Definition relay_corresponds d ws code :=
  forall w rt hs, well_placed relay_bounds w -> poll_contract relay_bounds w rt ->
    exists path, relay_input_path d w path /\
      (forall fuel, trips_left (copy_input w) + 2 <= fuel ->
       forall memory result, relay_run d ws w fuel memory result <->
          memory = relay_after d ws w path /\ result = relay_answer path) /\
      (frame_ready 104 w -> copy_linked rt -> relay_behavior d ws code w rt hs path).

Theorem relay_lowering d ws :
  -2147483648 <= d <= 2147483647 -> valid (relay_final d ws) = Some true ->
  let targets := map (relay_at d) ws in
  let inline := relay_inline d targets in
  let code := relay_code inline d targets in
  certified_output certify_relay (relay_final d ws) (relay_program d targets)
    (relay_interface inline) code /\
  relay_corresponds d targets code.
Proof.
  intros Fits Valid targets inline code. split; [exact (relay_output d ws Fits Valid)|].
  intros w rt hs Layout Poll.
  destruct (relay_decision d w Layout) as [path Path].
  exists path. split; [exact Path|]. split.
  - exact (relay_observed d targets w path Fits Valid Layout Path).
  - intros Ready Linked.
    exact (relay_execution d targets w rt hs path
      (prepare_relay _ _ _ _ Valid (result_shape d ws Fits) Layout Ready Poll) Linked Path).
Qed.

Theorem relay_loops_lowering md :
  valid md = Some true -> relay_loops md ->
  forall f, In (IFunc f) md ->
  exists it code, certified_output certify_relay md f it code /\
    exists d ws, md = relay_module d ws /\ relay_corresponds d ws code.
Proof.
  intros Valid (d & ws & Fits & ->) f [Member|[]]. injection Member as <-.
  destruct (relay_lowering d ws Fits Valid) as [Output Run].
  eexists. eexists. split; [exact Output|].
  exists d,(map (relay_at d) ws). now split.
Qed.
