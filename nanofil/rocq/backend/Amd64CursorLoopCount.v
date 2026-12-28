(** The loop performs exactly one reused byte load
    per requested trip. We count the actual instruction
    events in a completed trace.

    The shortest path from one byte load to the next
    takes 24 instructions. The longest path we take
    through the poll needs 28. This leaves no room
    for an extra load between two successive trips. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64LoopTrace Amd64LoopAttempt Amd64TraceDeterminism Amd64AuditWorld Amd64AuditCheck
  Amd64CursorLoop Amd64CursorLoopLocations Amd64CursorLoopAccess Amd64CursorLoopPoll
  Amd64CursorLoopVisits Amd64CursorLoopEntry Amd64CursorLoopReturn Amd64CursorLoopSpacing.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Counting events

    A trace records the position and the state after
    each instruction. We split its list of positions
    at the start of the next trip. *)

Definition byte_event (trace : procedure_trace) tick :=
  nth_error (map fst trace) tick = Some 55%Z.

Definition byte_count_from (trace : procedure_trace) tick :=
  count_occ Z.eq_dec (skipn tick (map fst trace)) 55%Z.

Lemma byte_count_step trace tick :
  byte_count_from trace tick =
    if match nth_error (map fst trace) tick with Some pc => Z.eqb 55 pc | _ => false end then
      S (byte_count_from trace (S tick))
    else byte_count_from trace (S tick).
Proof.
  unfold byte_count_from. generalize (map fst trace) as pcs.
  clear trace. intro pcs. revert pcs. induction tick as [|tick IH]; intros [|pc pcs];
    try reflexivity.
  - cbn [skipn nth_error count_occ]. destruct (Z.eq_dec pc 55) as [->|Other]; [reflexivity|].
    now rewrite (proj2 (Z.eqb_neq 55 pc) ltac:(congruence)).
  - apply IH.
Qed.

Lemma byte_count_one trace tick :
  byte_event trace tick ->
  byte_count_from trace tick = S (byte_count_from trace (S tick)).
Proof.
  unfold byte_event. intro Event. rewrite byte_count_step, Event. reflexivity.
Qed.

Lemma byte_count_none trace start finish :
  start <= finish ->
  (forall n, start <= n < finish -> ~ byte_event trace n) ->
  byte_count_from trace start = byte_count_from trace finish.
Proof.
  induction finish as [|finish IH]; intros Range NoneAt.
  - now replace start with 0 by lia.
  - destruct (Nat.eq_dec start (S finish)) as [->|Different]; [reflexivity|].
    rewrite (IH ltac:(lia) ltac:(intros n Inside; apply NoneAt; lia)).
    specialize (NoneAt finish ltac:(lia)). unfold byte_event in NoneAt.
    rewrite byte_count_step. destruct (nth_error _ finish) as [pc|]; [|reflexivity].
    rewrite (proj2 (Z.eqb_neq 55 pc) ltac:(congruence)). reflexivity.
Qed.

Lemma byte_event_time w rt hs trace :
  loop_trace rt hs repeat_byte_entry repeat_byte_code (initial w) trace ->
  forall n, byte_event trace n ->
    48 <= n /\ forall k, byte_event trace k -> k < n -> k + 24 <= n.
Proof.
  intros Path.
  assert (Arrive : forall n, byte_event trace n -> exists u, loop_arrival w rt hs n 55 u).
  { unfold byte_event. intros n Event. rewrite nth_error_map in Event.
    destruct (nth_error trace n) as [[pc out]|] eqn:At; [|discriminate].
    injection Event as ->. eexists. exact (visit_arrives _ _ _ _ _ _ _ 55 _ Path At). }
  intros n Event. destruct (Arrive _ Event) as (u & Seen).
  destruct (repeat_byte_time _ _ _ _ _ Seen) as [First Gap].
  split; [exact First|]. intros k Prev Before. destruct (Arrive _ Prev) as (v & Visit).
  exact (Gap _ _ Visit Before).
Qed.

Lemma load_event w rt hs fuel target t trace tick u :
  run_loop fuel rt hs repeat_byte_entry repeat_byte_code (initial w) =
    Some (Returned target,t,trace) ->
  loop_arrival w rt hs tick 55 u -> byte_event trace tick.
Proof.
  intros Run Seen.
  destruct (instruction_event _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Seen repeat_byte_site)
    as (_ & out & Event).
  unfold byte_event. now rewrite nth_error_map, Event.
Qed.

(** ## The last load and the intervening polls

    Once the counter reaches one, the machine returns
    too soon for another visit. On earlier trips we
    have both the current load and the next one in
    the trace. Their separation excludes a third
    visit in between. *)

Lemma last_byte_length w rt hs trace tick v u :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  loop_memory w -> loop_access w Read = Some ok ->
  loop_trace rt hs repeat_byte_entry repeat_byte_code (initial w) trace ->
  byte_trip w rt hs tick v u -> loop_trips v = 1%Z ->
  List.length trace <= tick + 28.
Proof.
  intros Layout Poll Memory Grant Path Trip Last.
  destruct (loop_iteration_end _ _ _ _ _ _ Layout Poll Memory Grant Trip)
    as (s & Exit & _).
  rewrite Last in Exit.
  destruct (loop_restore _ _ _ _ _ Layout Poll Memory Exit) as (r & Ready & _).
  destruct (loop_ret _ _ _ _ _ Layout Poll Memory Ready)
    as (fuel & target & t & full & Run & _ & Length & _).
  destruct (observed_prefix _ _ _ _ _ _ _ _ _ _ Run Path) as (rest & Prefix).
  rewrite Prefix, length_app in Length. lia.
Qed.

Lemma byte_count_last w rt hs trace tick :
  loop_trace rt hs repeat_byte_entry repeat_byte_code (initial w) trace ->
  byte_event trace tick -> List.length trace <= tick + 14 ->
  byte_count_from trace tick = 1.
Proof.
  intros Path Event Length. rewrite (byte_count_one _ _ Event).
  assert (Range : tick < List.length trace).
  { rewrite <- (length_map fst trace). apply nth_error_Some.
    unfold byte_event in Event. congruence. }
  rewrite (byte_count_none trace (S tick) (List.length trace) ltac:(lia)).
  - unfold byte_count_from. rewrite skipn_all2 by (rewrite length_map; lia). reflexivity.
  - intros n Inside At. destruct (byte_event_time _ _ _ _ Path _ At) as [_ Gap].
    specialize (Gap _ Event ltac:(lia)). lia.
Qed.

Lemma byte_count_next w rt hs trace tick next :
  loop_trace rt hs repeat_byte_entry repeat_byte_code (initial w) trace ->
  byte_event trace tick -> byte_event trace next ->
  tick < next <= tick + 28 ->
  byte_count_from trace tick = S (byte_count_from trace next).
Proof.
  intros Path Event Later Range. rewrite (byte_count_one _ _ Event).
  f_equal. apply byte_count_none; [lia|]. intros n Inside At.
  destruct (byte_event_time _ _ _ _ Path _ At) as [_ Gap].
  destruct (byte_event_time _ _ _ _ Path _ Later) as [_ More].
  specialize (Gap _ Event ltac:(lia)). specialize (More _ At ltac:(lia)). lia.
Qed.

Lemma trip_count_from w rt hs fuel target t trace budget :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  loop_memory w -> loop_origin rt -> loop_resumes w rt -> loop_access w Read = Some ok ->
  run_loop fuel rt hs repeat_byte_entry repeat_byte_code (initial w) =
    Some (Returned target,t,trace) ->
  forall tick v, loop_arrival w rt hs tick 41 v -> (loop_trips v <= Z.of_nat budget)%Z ->
    byte_count_from trace (tick+14) = Z.to_nat (loop_trips v).
Proof.
  intros Layout Poll Memory Origin Resume Grant Run.
  pose proof (finished_trace _ _ _ _ _ _ _ _ _ Run) as Path.
  induction budget as [|budget IH]; intros tick v Seen Limit.
  - pose proof (proj1 (loop_count v)). lia.
  - destruct (loop_byte_reached _ _ _ _ _ Layout Poll Memory Grant Seen) as (u & Load).
    pose proof (load_event _ _ _ _ _ _ _ _ _ Run (proj1 Load)) as Event.
    assert (Trip : byte_trip w rt hs tick v u) by exact (conj Seen Load).
    destruct (Z.eq_dec (loop_trips v) 1) as [Last|More].
    + pose proof (last_byte_length _ _ _ _ _ _ _ Layout Poll Memory Grant Path Trip Last)
        as Length.
      rewrite Last. exact (byte_count_last _ _ _ _ _ Path Event ltac:(lia)).
    + pose proof (proj1 (loop_count v)).
      destruct (loop_iteration_next _ _ _ _ _ _ Layout Poll Memory Origin Resume Grant Trip
        ltac:(lia)) as (next & s & ContinueAt & Times & Count & _).
      destruct (loop_byte_reached _ _ _ _ _ Layout Poll Memory Grant ContinueAt) as (b & Later).
      pose proof (load_event _ _ _ _ _ _ _ _ _ Run (proj1 Later)) as Next.
      rewrite (byte_count_next _ _ _ _ _ _ Path Event Next ltac:(lia)).
      rewrite (IH _ _ ContinueAt ltac:(lia)). lia.
Qed.

Theorem loop_trace_count w rt hs fuel target t trace :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  loop_memory w -> loop_limit w -> loop_origin rt -> loop_resumes w rt ->
  loop_access w Write = Some ok ->
  run_loop fuel rt hs repeat_byte_entry repeat_byte_code (initial w) =
    Some (Returned target,t,trace) ->
  count_occ Z.eq_dec (map fst trace) 55%Z = Z.to_nat (requested_trips w).
Proof.
  intros Layout Poll Memory Limit Origin Resume Grant Run.
  destruct (loop_begin w rt hs Layout Poll Memory Limit Origin Grant)
    as (first & Begin & Count & _).
  assert (Trips : loop_trips first = requested_trips w) by (unfold loop_trips; now rewrite Count).
  pose proof (finished_trace _ _ _ _ _ _ _ _ _ Run) as Path.
  change (byte_count_from trace 0 = Z.to_nat (requested_trips w)).
  rewrite (byte_count_none trace 0 48 ltac:(lia)).
  - rewrite <- Trips. exact (trip_count_from _ _ _ _ _ _ _ (Z.to_nat (loop_trips first))
      Layout Poll Memory Origin Resume (loop_read_grant _ Grant) Run _ _ Begin ltac:(lia)).
  - intros n Range At. pose proof (proj1 (byte_event_time _ _ _ _ Path _ At)). lia.
Qed.
