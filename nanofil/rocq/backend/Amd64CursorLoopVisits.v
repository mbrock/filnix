(** The counter in the loop is a 64-bit machine word.
    A positive initial count gives that many visits.
    Zero gives a full turn through the word range because
    the first test occurs after the decrement.

    We locate each iteration by its ordinal. Polls may
    change the interval between visits. Each visit still
    loads its word and the fourth byte of that word under
    the renewed permission. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Amd64Word Amd64Machine Amd64Flow Amd64TraceDeterminism Amd64NativeHeap
  Amd64AuditWorld Amd64AuditCheck Amd64CursorLoop Amd64CursorLoopLocations
  Amd64CursorLoopAccess Amd64CursorLoopPoll.
Local Open Scope Z_scope.

Definition trips_left x := if x =? 0 then size_modulus S64 else x.
Definition loop_trips v := trips_left (get_reg S64 R12 v).

Lemma loop_count v :
  1 <= loop_trips v <= size_modulus S64 /\ loop_decrement v = loop_trips v - 1.
Proof.
  pose proof (get_reg_range S64 R12 v) as Range.
  unfold loop_trips, trips_left, loop_decrement.
  destruct (get_reg S64 R12 v =? 0) eqn:Zero.
  - apply Z.eqb_eq in Zero. rewrite Zero. split; [unfold size_modulus; cbn; lia|reflexivity].
  - apply Z.eqb_neq in Zero. rewrite wrap_small by lia. lia.
Qed.

(** ## One iteration

    The count and the sum occupy distinct registers.
    The branch selects the exit exactly when one trip
    remains. The other branch carries the reduced
    count through the poll. *)

Definition byte_trip w rt hs tick v u :=
  loop_arrival w rt hs tick 41 v /\
  loop_arrival w rt hs (tick+14) 55 u /\
  get_reg S64 R12 u = get_reg S64 R12 v /\
  get_reg S64 R10 u = loop_word_now w u.

Lemma loop_iteration_end w rt hs tick v u :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  loop_memory w -> loop_access w Read = Some ok ->
  byte_trip w rt hs tick v u ->
  exists t, loop_arrival w rt hs (tick+19) (if loop_trips v =? 1 then 71%nat else 60%nat) t /\
    get_reg S64 R10 t = loop_trips v - 1 /\ get_reg S64 R11 t = loop_sum w u.
Proof.
  intros Layout Poll Memory Grant (_ & Load & Count & Word).
  destruct (loop_sum_ready _ _ _ _ _ Layout Poll Memory Grant Load Word)
    as (s & Sum & Reg & Result).
  destruct (loop_count_branch _ _ _ _ _ Sum) as (t & Branch & Dec & Kept).
  assert (Steps : loop_decrement s = loop_trips v - 1).
  { rewrite (proj2 (loop_count s)). unfold loop_trips. now rewrite Reg, Count. }
  assert (Zero : (loop_decrement s =? 0) = (loop_trips v =? 1)).
  { rewrite Steps. apply Bool.eq_true_iff_eq. rewrite !Z.eqb_eq. lia. }
  rewrite Zero, <- !Nat.add_assoc in Branch.
  exists t. split; [exact Branch|]. split; congruence.
Qed.

Theorem loop_iteration_next w rt hs tick v u :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  loop_memory w -> loop_origin rt -> loop_resumes w rt -> loop_access w Read = Some ok ->
  byte_trip w rt hs tick v u -> 1 < loop_trips v ->
  exists next t, loop_arrival w rt hs next 41 t /\
    (next = (tick+24)%nat \/ next = (tick+28)%nat) /\
    loop_trips t = loop_trips v - 1 /\ same_headers (objects w) v t.
Proof.
  intros Layout Poll Memory Origin Resume Grant Trip More.
  destruct (loop_iteration_end _ _ _ _ _ _ Layout Poll Memory Grant Trip)
    as (s & Branch & Dec & _).
  rewrite (proj2 (Z.eqb_neq (loop_trips v) 1) ltac:(lia)) in Branch.
  destruct (loop_backedge _ _ _ _ _ Layout Poll Memory Origin Resume Branch)
    as (t & Next & Kept & After & _).
  pose proof (repeat_byte_live _ _ _ _ 41 _ Layout Poll ltac:(lia) (proj1 Trip)) as Before.
  exists (tick+19+poll_steps w s)%nat,t. split; [exact Next|]. split.
  - unfold poll_steps. destruct (Amd64Poll.poll_clear _ _); lia.
  - split; [|exact (proj1 (loop_join _ _ _ Before After))].
    unfold loop_trips at 1. unfold trips_left. rewrite Kept, Dec.
    now rewrite (proj2 (Z.eqb_neq (loop_trips v - 1) 0) ltac:(lia)).
Qed.

(** ## Every trip and the last sum

    The index starts at zero. Each back edge reduces
    the remaining count by exactly one, independent
    of the path through the poll. We keep the times
    of the visits to distinguish successive reads of
    the same address. *)

Theorem loop_trip_at w rt hs start first index :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  loop_memory w -> loop_origin rt -> loop_resumes w rt -> loop_access w Read = Some ok ->
  loop_arrival w rt hs start 41 first -> Z.of_nat index < loop_trips first ->
  exists tick v u, byte_trip w rt hs tick v u /\
    (start + 24*index <= tick <= start + 28*index)%nat /\
    loop_trips v = loop_trips first - Z.of_nat index /\ same_headers (objects w) first v.
Proof.
  intros Layout Poll Memory Origin Resume Grant Begin.
  pose proof (repeat_byte_live _ _ _ _ 41 _ Layout Poll ltac:(lia) Begin) as Initial.
  induction index as [|index IH]; intro Range.
  - destruct (loop_byte_reached _ _ _ _ _ Layout Poll Memory Grant Begin) as (u & Load).
    exists start,first,u. split; [exact (conj Begin Load)|].
    split; [lia|]. split; [lia|exact (proj1 (loop_join _ _ _ Initial Initial))].
  - destruct (IH ltac:(lia)) as (tick & v & u & Trip & Bounds & Count & _).
    destruct (loop_iteration_next _ _ _ _ _ _ Layout Poll Memory Origin Resume Grant Trip
      ltac:(lia)) as (next & t & Next & Cost & Kept & _).
    destruct (loop_byte_reached _ _ _ _ _ Layout Poll Memory Grant Next) as (b & Load).
    pose proof (repeat_byte_live _ _ _ _ 41 _ Layout Poll ltac:(lia) Next) as Now.
    exists next,t,b. split; [exact (conj Next Load)|].
    split; [lia|]. split; [lia|exact (proj1 (loop_join _ _ _ Initial Now))].
Qed.

Lemma loop_distinct_trips w rt hs tick tick' v v' u u' :
  byte_trip w rt hs tick v u -> byte_trip w rt hs tick' v' u' ->
  loop_trips v <> loop_trips v' -> tick <> tick'.
Proof.
  intros (First & _) (Second & _) Different ->. apply Different.
  now rewrite (arrival_state _ _ _ _ _ _ _ _ _ _ First Second).
Qed.

Theorem loop_exit_reached w rt hs start first :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  loop_memory w -> loop_origin rt -> loop_resumes w rt -> loop_access w Read = Some ok ->
  loop_arrival w rt hs start 41 first ->
  exists tick v u t, byte_trip w rt hs tick v u /\ loop_trips v = 1 /\
    loop_arrival w rt hs (tick+19) 71 t /\ get_reg S64 R11 t = loop_sum w u /\
    (start + 24 * Z.to_nat (loop_trips first - 1) <= tick <=
     start + 28 * Z.to_nat (loop_trips first - 1))%nat.
Proof.
  intros Layout Poll Memory Origin Resume Grant Begin.
  pose proof (proj1 (loop_count first)) as Limit.
  destruct (loop_trip_at _ _ _ _ _ (Z.to_nat (loop_trips first - 1))
    Layout Poll Memory Origin Resume Grant Begin ltac:(lia))
    as (tick & v & u & Trip & Bounds & Count & _).
  assert (Last : loop_trips v = 1) by lia.
  destruct (loop_iteration_end _ _ _ _ _ _ Layout Poll Memory Grant Trip)
    as (t & Exit & _ & Sum).
  rewrite Last in Exit. exists tick,v,u,t.
  exact (conj Trip (conj Last (conj Exit (conj Sum Bounds)))).
Qed.
