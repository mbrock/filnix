(** We account for the memory operand of every instruction
    the machine reaches, including an instruction that faults.
    A machine trace records only completed instructions. We
    use the state just before each attempted instruction to
    add its operand to the earlier events. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Labels Amd64Procedure Amd64ProcedureFlow
  Amd64ProcedureLoop Amd64LoopAttempt Amd64LoopTrace Amd64Observation
  Amd64AuditDecode Amd64AuditDecodeProof Amd64ReadbackTrace.
From Backend Require Import Amd64TraceDeterminism Amd64AuditBlocked
  Amd64CursorBlocked Amd64CursorByteFault Amd64EmitWalk.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition ordered_attempts rt hs entry code s events :=
  forall tick pc v name suffix args before,
    arrives rt hs entry code s tick pc v ->
    nth_error code pc = Some (Ins name suffix args) ->
    loop_trace rt hs entry code s before ->
    List.length before = tick ->
    state_after s before = v /\
    exists later, events = payload_trace code s before ++ observe_payload code pc v ++ later.

Definition full_observation rt hs entry code s full :=
  loop_trace rt hs entry code s full /\
  forall tr, loop_trace rt hs entry code s tr -> exists tail, full = tr ++ tail.

Lemma full_prefix rt hs entry code s full tr :
  full_observation rt hs entry code s full ->
  loop_trace rt hs entry code s tr ->
  firstn (List.length tr) full = tr.
Proof.
  intros (_ & All) Seen. destruct (All tr Seen) as (tail & ->).
  rewrite firstn_app, firstn_all, Nat.sub_diag. now rewrite app_nil_r.
Qed.

Lemma payload_append code s tr tail :
  payload_trace code s (tr ++ tail) =
    payload_trace code s tr ++ payload_trace code (state_after s tr) tail.
Proof.
  revert s. unfold payload_trace. induction tr as [|[pc v] tr IH]; intro s; [reflexivity|].
  cbn [projected state_after app]. now rewrite IH, app_assoc.
Qed.

Lemma successful_attempt rt hs entry code s full tick pc v name suffix args act t before extra :
  full_observation rt hs entry code s full ->
  arrives rt hs entry code s tick pc v ->
  nth_error code pc = Some (Ins name suffix args) ->
  procedure_step rt (hs tick pc) (Ins name suffix args) v = Some (act,t) ->
  loop_trace rt hs entry code s before ->
  List.length before = tick ->
  state_after s before = v /\
  exists later, payload_trace code s full ++ extra =
    payload_trace code s before ++ observe_payload code pc v ++ later.
Proof.
  intros All Seen At Step Tr Len.
  destruct (arrival_trace _ _ _ _ _ _ _ _ Seen) as (path & Count & State & More).
  assert (Equal : before = path).
  { specialize (More [] (ObserveNothing _ _ _ _ _ _)). rewrite app_nil_r in More.
    rewrite <- (full_prefix _ _ _ _ _ _ _ All Tr),
            <- (full_prefix _ _ _ _ _ _ _ All More).
    now rewrite Len, Count. }
  subst path. split; [exact State|].
  specialize (More _ (ObserveLast _ _ _ _ _ _ _ _ _ _ _ At Step)).
  destruct (proj2 All _ More) as (rest & ->).
  exists (payload_trace code t rest ++ extra).
  rewrite <- app_assoc, payload_append, State.
  unfold payload_trace. cbn [app projected]. now rewrite Nat2Z.id, !app_assoc.
Qed.


Theorem finished_attempts fuel rt hs entry code s why t tr :
  run_loop fuel rt hs entry code s = Some (why,t,tr) ->
  full_observation rt hs entry code s tr /\
  ordered_attempts rt hs entry code s (payload_trace code s tr).
Proof.
  intro Run.
  assert (Full : full_observation rt hs entry code s tr).
  { split; [eapply finished_trace; eauto|].
    intros before Trace. eapply observed_prefix; eauto. }
  split; [exact Full|].
  intros tick pc v name suffix args before Seen At Trace Len.
  destruct (arrival_suffix _ _ _ _ _ _ _ _ _ _ _ _ Run Seen)
    as (_ & [|k] & tail & Rest & _); [discriminate|].
  cbn [run_at] in Rest. rewrite At in Rest.
  destruct (procedure_step _ _ _ _) as [[act u]|] eqn:Step; [|discriminate].
  pose proof (successful_attempt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ []
    Full Seen At Step Trace Len) as History.
  now rewrite app_nil_r in History.
Qed.

(** ## The last attempt

    When the runner reports a blocked instruction, every
    earlier arrival has a completed step. At the final
    arrival we recover the same machine state from the
    full trace and add exactly one pending observation. *)

Theorem stopped_attempts fuel rt hs entry code s n last v full :
  first_blocked fuel rt hs entry code s = Some (n,last) ->
  arrives rt hs entry code s n last v ->
  full_observation rt hs entry code s full ->
  List.length full = n -> state_after s full = v ->
  ordered_attempts rt hs entry code s
    (payload_trace code s full ++ observe_payload code last v).
Proof.
  intros Blocked End All Count State.
  intros tick pc u name suffix args before Seen At Tr Len.
  destruct (blocked_attempts _ _ _ _ _ _ _ _ _ _ _ _ _ _ Blocked Seen At)
    as [(_ & dst & t & next & Step & _)|(-> & -> & _)].
  - eapply successful_attempt; eauto.
  - pose proof (arrival_state _ _ _ _ _ _ _ _ _ _ Seen End) as ->.
    pose proof (full_prefix _ _ _ _ _ _ _ All Tr) as Equal.
    rewrite Len, <- Count, firstn_all in Equal. subst before.
    split; [exact State|]. exists []. now rewrite app_nil_r.
Qed.

Lemma walk_observed rt hs code tick pc u xs k next v :
  walk rt hs code tick pc u xs k next v ->
  exists tr, observes rt hs code tick pc u tr /\
    tick + List.length tr = k /\ state_after u tr = v /\
    payload_trace code u tr = xs.
Proof.
  intro W. induction W.
  - exists []. split; [constructor|].
    split; [apply Nat.add_0_r|now split].
  - destruct IHW as (tail & Observe & Facts). exists tail.
    split; [eapply ObserveLabel; eauto|exact Facts].
  - destruct IHW as (tail & Observe & Count & State & Events).
    exists ((Z.of_nat pc,t) :: tail). split.
    + eapply ObserveNext; eauto.
    + split; [cbn [List.length]; lia|]. split; [exact State|].
      unfold payload_trace in *. cbn [projected]. now rewrite Nat2Z.id, Events.
Qed.


Definition fault_prefix rt hs entry code s tick pc v tr :=
  arrives rt hs entry code s tick pc v /\
  (exists fuel, first_blocked fuel rt hs entry code s = Some (tick,pc)) /\
  (forall fuel, run_loop fuel rt hs entry code s = None) /\
  full_observation rt hs entry code s tr /\
  List.length tr = tick /\ state_after s tr = v /\
  ordered_attempts rt hs entry code s
    (payload_trace code s tr ++ observe_payload code pc v).

Theorem walk_fault rt hs entry code s start events tick pc v l op :
  unique_labels code = true -> label_pc code entry = Some start ->
  walk rt hs code 0 start s events tick pc v ->
  nth_error code pc = Some l -> audit_decode l = Some op ->
  audit_step rt (hs tick pc) op v = None ->
  exists tr, fault_prefix rt hs entry code s tick pc v tr /\
    payload_trace code s tr = events /\ observe_payload code pc v = payload_events op v.
Proof.
  intros Unique Entry Path At Decode Fail.
  pose proof (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ Path
    (ArriveEntry rt hs entry code s start Entry)) as End.
  assert (Pending : blocked_at 1 rt hs code tick pc v = Some (tick,pc)).
  { destruct (decoded_instruction _ _ Decode) as (name & suffix & args & ->).
    cbn [blocked_at]. rewrite At. now rewrite (audit_decode_sound _ _ _ _ _ Decode), Fail. }
  destruct (arrival_blocked _ _ _ _ _ _ _ _ Unique End _ _ _ Pending) as (fuel & Blocked).
  destruct (walk_observed _ _ _ _ _ _ _ _ _ _ Path)
    as (tr & Observe & Count & State & Events).
  destruct (first_blocked_trace _ _ _ _ _ _ _ _ Blocked)
    as (full & Run & Len & All).
  assert (Full : full_observation rt hs entry code s full).
  { split; [eapply observed_loop; eauto|]. intros xs Seen. now apply All. }
  assert (Trace : loop_trace rt hs entry code s tr) by (exists start; auto).
  pose proof (full_prefix _ _ _ _ _ _ _ Full Trace) as Equal.
  cbn [Nat.add] in Count. rewrite Count, <- Len, firstn_all in Equal. subst full.
  exists tr. split.
  - split; [exact End|]. split; [now exists fuel|].
    split; [exact (proj2 (first_blocked_sound _ _ _ _ _ _ _ _ Blocked))|].
    split; [exact Full|]. split; [exact Count|]. split; [exact State|].
    eapply stopped_attempts; eauto.
  - split; [exact Events|]. unfold observe_payload. now rewrite At, Decode.
Qed.


(** ## Independence from the fuel budget

    We report a result once the machine has enough fuel
    to reach the final instruction. Every budget that
    produces a result gives the same state and trace. *)

Definition completes rt hs entry code s why t tr :=
  (exists bound, forall fuel, bound <= fuel ->
    run_loop fuel rt hs entry code s = Some (why,t,tr)) /\
  (forall fuel other u xs,
    run_loop fuel rt hs entry code s = Some (other,u,xs) ->
    other = why /\ u = t /\ xs = tr) /\
  full_observation rt hs entry code s tr /\
  ordered_attempts rt hs entry code s (payload_trace code s tr).

Lemma run_completes fuel rt hs entry code s why t tr :
  run_loop fuel rt hs entry code s = Some (why,t,tr) ->
  completes rt hs entry code s why t tr.
Proof.
  intro Run. split.
  - exists fuel. intros budget More. eapply run_loop_more; eauto.
  - split; [|exact (finished_attempts _ _ _ _ _ _ _ _ _ Run)].
    intros budget other u xs Result.
    pose proof (run_loop_more fuel (fuel + budget) _ _ _ _ _ _ _ _ ltac:(lia) Run) as A.
    pose proof (run_loop_more budget (fuel + budget) _ _ _ _ _ _ _ _ ltac:(lia) Result) as B.
    rewrite A in B. now injection B as <- <- <-.
Qed.
