(** An observer can stop after any number of steps. For a
    fixed entry state, runtime and choice of undefined flags,
    every observer sees the same instructions and states up
    to the point where one stops. The agreement extends to
    the instruction about to execute, even if it faults. *)

From Stdlib Require Import List ZArith Bool Lia.
From Backend Require Import Asm Amd64Labels Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureFlow
  Amd64ProcedureLoop Amd64LoopTrace Amd64LoopGuard Amd64LoopAttempt.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Agreement on executed instructions

    Longer observations cannot change an earlier event.
    The two observers may choose any limits on the number of
    assembly lines they are willing to follow. *)

Lemma observe_more short long rt hs code tick pc s :
  short <= long ->
  exists rest,
    observe_at long rt hs code tick pc s =
    observe_at short rt hs code tick pc s ++ rest.
Proof.
  revert long tick pc s.
  induction short as [|k IH]; intros [|m] tick pc s Le; try solve [eexists; reflexivity | lia].
  apply Nat.succ_le_mono in Le.
  cbn [observe_at].
  destruct (nth_error code pc) as [[[|name]| |op suffix args|]|];
    try solve [exists []; reflexivity].
  - apply IH. exact Le.
  - destruct (procedure_step _ _ _ _) as [[[dst|reason] u]|];
      try solve [exists []; reflexivity].
    destruct (next_pc code pc dst) as [next|]; [|exists []; reflexivity].
    destruct (IH m (S tick) next u Le) as [rest Run].
    exists rest. now rewrite Run.
Qed.

Lemma event_prefix {A} (xs ys : list A) n a :
  nth_error xs n = Some a ->
  nth_error (xs ++ ys) n = Some a /\ firstn n (xs ++ ys) = firstn n xs.
Proof.
  intro Found. assert (Bound : n < length xs) by (apply nth_error_Some; congruence).
  rewrite nth_error_app1 by exact Bound. rewrite firstn_app.
  replace (n - length xs) with 0 by lia. now rewrite app_nil_r.
Qed.

Theorem observations_agree rt hs entry code s first second n a b :
  loop_trace rt hs entry code s first ->
  loop_trace rt hs entry code s second ->
  nth_error first n = Some a -> nth_error second n = Some b ->
  a = b /\ state_after s (firstn n first) = state_after s (firstn n second).
Proof.
  intros (pc & Start & Path1) (pc' & Start' & Path2) Ha Hb.
  rewrite Start in Start'. injection Start' as <-.
  destruct (path_observe_at _ _ _ _ _ _ _ Path1) as [i Run1].
  destruct (path_observe_at _ _ _ _ _ _ _ Path2) as [j Run2].
  destruct (observe_more i (Nat.max i j) rt hs code 0 pc s (Nat.le_max_l i j)) as [xs E1].
  destruct (observe_more j (Nat.max i j) rt hs code 0 pc s (Nat.le_max_r i j)) as [ys E2].
  rewrite Run1 in E1. rewrite Run2 in E2.
  destruct (event_prefix first xs n a Ha) as [A P].
  destruct (event_prefix second ys n b Hb) as [B Q].
  rewrite <- E1 in A, P. rewrite <- E2 in B, Q.
  split; congruence.
Qed.

(** ## Agreement on the next instruction

    Crossing a label leaves the count unchanged. Two pending
    instructions at the same event number therefore have the
    same input and position, even if neither can execute. *)

Local Lemma arrival_agreement rt hs entry code s n i j u v :
  arrives rt hs entry code s n i u ->
  arrives rt hs entry code s n j v ->
  u = v /\ forall k op sz args, nth_error code k = Some (Ins op sz args) ->
    (i <= k <-> j <= k).
Proof.
  intro Left. revert j v.
  induction Left as [i Start|n i u name Left IH LabelAt
    |n i u op sz args dst v next Left IH Line Step Next]; intros j w Right.
  - remember 0 as tick eqn:E in Right.
    induction Right as [j Start'|m j w name Right IHR LabelAt|]; [| |discriminate].
    + assert (i = j) by congruence. subst j. split; [reflexivity|tauto].
    + destruct (IHR E) as [State Bounds]. split; [exact State|].
      intros k f z a At. rewrite (Bounds k f z a At).
      assert (j <> k) by congruence. lia.
  - destruct (IH j w Right) as [State Bounds]. split; [exact State|].
    intros k f z a At. rewrite <- (Bounds k f z a At).
    assert (i <> k) by congruence. lia.
  - remember (S n) as tick eqn:E in Right.
    induction Right as [|m j w name Right IHR LabelAt
      |m j w f z a target out after Right IHR At Go After]; [discriminate| |].
    + destruct (IHR E) as [State Bounds]. split; [exact State|].
      intros k f z a At. rewrite (Bounds k f z a At).
      assert (j <> k) by congruence. lia.
    + injection E as ->. destruct (IH j w Right) as [-> Bounds].
      assert (i = j) by (pose proof (Bounds i _ _ _ Line);
        pose proof (Bounds j _ _ _ At); lia).
      subst j. rewrite Line in At. injection At as <- <- <-.
      rewrite Step in Go. injection Go as <- <-.
      assert (next = after) by congruence. subst after. split; [reflexivity|tauto].
Qed.

Lemma arrival_state rt hs entry code s n i j u v :
  arrives rt hs entry code s n i u ->
  arrives rt hs entry code s n j v ->
  u = v.
Proof.
  intros A B. exact (proj1 (arrival_agreement _ _ _ _ _ _ _ _ _ _ A B)).
Qed.

Theorem pending_unique rt hs entry code s n i j u v op suffix args other sz ops :
  arrives rt hs entry code s n i u ->
  arrives rt hs entry code s n j v ->
  nth_error code i = Some (Ins op suffix args) ->
  nth_error code j = Some (Ins other sz ops) ->
  i = j /\ u = v.
Proof.
  intros A B I J.
  destruct (arrival_agreement _ _ _ _ _ _ _ _ _ _ A B) as [State Bounds].
  split; [|exact State].
  pose proof (Bounds i _ _ _ I). pose proof (Bounds j _ _ _ J). lia.
Qed.

(** ## Comparing an observation with a complete run

    A complete run lets us relate a landing at an instruction
    to its event in the trace. Every instruction the machine
    reaches in such a run finishes, so we can also recover
    its outgoing state. *)

Theorem observed_prefix fuel rt hs entry code s why t full tr :
  run_loop fuel rt hs entry code s = Some (why,t,full) ->
  loop_trace rt hs entry code s tr ->
  exists rest, full = tr ++ rest.
Proof.
  intros Run (pc & Start & Path). unfold run_loop in Run.
  rewrite Start in Run. destruct (unique_labels code); [|discriminate].
  remember O as tick in Path, Run. clear Heqtick Start.
  revert fuel full Run. induction Path; intros [|fuel] full Run; try discriminate.
  - now exists full.
  - cbn [run_at] in Run. rewrite H in Run. exact (IHPath fuel full Run).
  - cbn [run_at] in Run. rewrite H, H0 in Run.
    destruct action as [dst|reason].
    + destruct (next_pc code pc dst) as [next|]; [|discriminate].
      destruct (run_at _ _ _ _ _ _ _) as [[[last v] tail]|]; [|discriminate].
      injection Run as _ _ <-. now exists tail.
    + injection Run as _ _ <-. now exists [].
  - cbn [run_at] in Run. rewrite H, H0, H1 in Run.
    destruct (run_at _ _ _ _ _ _ _) as [[[last v] tail]|] eqn:Rest; [|discriminate].
    injection Run as -> -> <-. destruct (IHPath fuel tail Rest) as [later ->].
    now exists later.
Qed.

(** A completed run has enough fuel to resume from each arrival.
    The instruction count selects both the incoming state and
    the suffix of the trace that starts there. *)
Lemma arrival_suffix fuel rt hs entry code s why t tr n pc u :
  run_loop fuel rt hs entry code s = Some (why,t,tr) ->
  arrives rt hs entry code s n pc u ->
  at_event s tr n = u /\
  exists k tail, run_at k rt hs code n pc u = Some (why,t,tail) /\
    forall j, nth_error tr (n+j) = nth_error tail j.
Proof.
  intros Run Here. induction Here as [pc Entry|n pc u name Prev IH LabelAt
    |n pc u op suffix args dst v next Prev IH Line Step Next].
  - unfold run_loop in Run. rewrite Entry in Run.
    destruct (unique_labels code); [|discriminate].
    split; [reflexivity|]. exists fuel,tr. auto.
  - destruct IH as (State & [|k] & tail & Rest & Index); [discriminate|].
    cbn [run_at] in Rest. rewrite LabelAt in Rest.
    split; [exact State|]. exists k,tail. exact (conj Rest Index).
  - destruct IH as (_ & [|k] & tail & Rest & Index); [discriminate|].
    cbn [run_at] in Rest. rewrite Line, Step, Next in Rest.
    cbn [next_tick] in Rest.
    destruct (run_at _ _ _ _ _ _ _) as [[[reason final] more]|] eqn:RunNext; [|discriminate].
    injection Rest as -> -> <-. split.
    + unfold at_event. apply (Amd64LoopPredecessor.state_after_event _ _ _ (Z.of_nat pc)).
      specialize (Index O). now rewrite Nat.add_0_r in Index.
    + exists k,more. split; [exact RunNext|].
      intro j. rewrite Nat.add_succ_l, <- Nat.add_succ_r. apply Index.
Qed.

(** A fault would prevent the runner from returning a trace.
    Each arrival at an instruction in a completed run therefore
    produces an event. *)
Theorem instruction_event fuel rt hs entry code s why t tr n pc u op sz args :
  run_loop fuel rt hs entry code s = Some (why,t,tr) ->
  arrives rt hs entry code s n pc u ->
  nth_error code pc = Some (Ins op sz args) ->
  at_event s tr n = u /\ exists out, nth_error tr n = Some (Z.of_nat pc,out).
Proof.
  intros Run Here Line.
  destruct (arrival_suffix _ _ _ _ _ _ _ _ _ _ _ _ Run Here)
    as (State & [|k] & tail & Rest & Index); [discriminate|].
  split; [exact State|]. specialize (Index O). rewrite Nat.add_0_r in Index.
  cbn [run_at] in Rest. rewrite Line in Rest.
  destruct (procedure_step rt (hs n pc) (Ins op sz args) u) as [[[dst|reason] out]|]; [| |discriminate].
  - destruct (next_pc _ _ _) as [next|]; [|discriminate].
    destruct (run_at _ _ _ _ _ _ _) as [[[last final] more]|]; [|discriminate].
    injection Rest as _ _ <-. now exists out.
  - injection Rest as _ _ <-. now exists out.
Qed.
