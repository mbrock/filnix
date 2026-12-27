(** A memory instruction can execute in a function that never
    returns. A later fault can also prevent the procedure runner
    from returning a trace. We keep the events through any
    finite number of steps, so we can reason about accesses
    before a fault or in an infinite loop.

    Each event records a successful instruction step. Walking
    past a label leaves the state and the instruction count
    unchanged. A branch looks up its target in the entire
    procedure, including the lines before the branch. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Backend Require Import Asm Layout Amd64Labels Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Finite observations

    We can stop observing before any line. After recording an
    instruction we can follow it with further events only if it
    continues to a known program counter. This rule also admits
    the final event at a return or a failure reporter. *)

Inductive observes (rt : linkage) (hs : nat -> nat -> havoc) (code : list line) :
    nat -> nat -> machine -> procedure_trace -> Prop :=
| ObserveNothing tick pc s :
    observes rt hs code tick pc s []
| ObserveLabel tick pc s name tr :
    nth_error code pc = Some (Label (LSym name)) ->
    observes rt hs code tick (S pc) s tr ->
    observes rt hs code tick pc s tr
| ObserveLast tick pc s op suffix args action u :
    nth_error code pc = Some (Ins op suffix args) ->
    procedure_step rt (hs tick pc) (Ins op suffix args) s = Some (action,u) ->
    observes rt hs code tick pc s [(Z.of_nat pc,u)]
| ObserveNext tick pc s op suffix args dst u next tr :
    nth_error code pc = Some (Ins op suffix args) ->
    procedure_step rt (hs tick pc) (Ins op suffix args) s = Some (Continue dst,u) ->
    next_pc code pc dst = Some next ->
    observes rt hs code (S tick) next u tr ->
    observes rt hs code tick pc s ((Z.of_nat pc,u) :: tr).

Definition loop_trace rt hs entry code s tr :=
  exists start, label_pc code entry = Some start /\
    observes rt hs code 0 start s tr.

Lemma observations_shorten rt hs code tick pc s tr n :
  observes rt hs code tick pc s tr ->
  observes rt hs code tick pc s (firstn n tr).
Proof.
  intro Seen. revert n. induction Seen; intros [|n]; try apply ObserveNothing.
  - eapply ObserveLabel; eauto.
  - cbn. rewrite firstn_nil. eapply ObserveLast; eauto.
  - cbn. eapply ObserveNext; eauto.
Qed.

Lemma trace_shorten rt hs entry code s tr n :
  loop_trace rt hs entry code s tr ->
  loop_trace rt hs entry code s (firstn n tr).
Proof.
  intros (pc & Start & Path). exists pc. split; [exact Start|].
  now apply observations_shorten.
Qed.

(** ## Execution through a chosen line budget

    We retain the earlier events when the machine can make
    no further progress. The observer stops after the chosen
    number of lines, even in a loop with no exit. *)

Fixpoint observe_at fuel rt (hs : nat -> nat -> havoc) code tick pc s : procedure_trace :=
  match fuel with
  | O => []
  | S k =>
      match nth_error code pc with
      | Some (Label (LSym _)) => observe_at k rt hs code tick (S pc) s
      | Some (Ins op suffix args) =>
          match procedure_step rt (hs tick pc) (Ins op suffix args) s with
          | None => []
          | Some (Stop _,u) => [(Z.of_nat pc,u)]
          | Some (Continue dst,u) =>
              (Z.of_nat pc,u) ::
                match next_pc code pc dst with
                | None => []
                | Some next => observe_at k rt hs code (S tick) next u
                end
          end
      | _ => []
      end
  end.

Definition observe_loop fuel rt hs entry code s :=
  match label_pc code entry with
  | Some pc => Some (observe_at fuel rt hs code 0 pc s)
  | None => None
  end.

Lemma observe_at_path fuel rt hs code tick pc s :
  observes rt hs code tick pc s (observe_at fuel rt hs code tick pc s).
Proof.
  revert tick pc s. induction fuel as [|k IH]; intros tick pc s; [apply ObserveNothing|].
  cbn [observe_at]. destruct (nth_error code pc) as [[[|name]| |op suffix args|]|] eqn:Line;
    try apply ObserveNothing.
  - eapply ObserveLabel; [exact Line|apply IH].
  - destruct (procedure_step _ _ _ _) as [[[dst|reason] u]|] eqn:Step.
    + destruct (next_pc code pc dst) as [next|] eqn:Next.
      * eapply ObserveNext; [exact Line|exact Step|exact Next|apply IH].
      * eapply ObserveLast; eassumption.
    + eapply ObserveLast; eassumption.
    + apply ObserveNothing.
Qed.

Theorem observed_loop fuel rt hs entry code s tr :
  observe_loop fuel rt hs entry code s = Some tr ->
  loop_trace rt hs entry code s tr.
Proof.
  unfold observe_loop. destruct (label_pc code entry) as [pc|] eqn:Start; [|discriminate].
  intro H. injection H as <-. exists pc. split; [exact Start|apply observe_at_path].
Qed.

Lemma path_observe_at rt hs code tick pc s tr :
  observes rt hs code tick pc s tr ->
  exists fuel, observe_at fuel rt hs code tick pc s = tr.
Proof.
  intro Seen. induction Seen.
  - exists 0. reflexivity.
  - destruct IHSeen as [k Run]. exists (S k). cbn [observe_at]. now rewrite H.
  - exists 1. cbn [observe_at]. rewrite H,H0.
    destruct action as [dst|reason]; [destruct (next_pc code pc dst)|]; reflexivity.
  - destruct IHSeen as [k Run]. exists (S k). cbn [observe_at]. now rewrite H,H0,H1,Run.
Qed.

Theorem observable_iff rt hs entry code s tr :
  loop_trace rt hs entry code s tr <->
  exists fuel, observe_loop fuel rt hs entry code s = Some tr.
Proof.
  split.
  - intros (pc & Start & Path). destruct (path_observe_at _ _ _ _ _ _ _ Path) as [k Eq].
    exists k. unfold observe_loop. now rewrite Start, Eq.
  - intros (fuel & Run). eapply observed_loop. exact Run.
Qed.

(** ## Complete calls

    When the procedure returns or reaches a reporter, both
    runners collect exactly the same events. This lets a proof
    about a finite observation apply to a complete run. *)

Lemma observe_finished fuel rt hs code tick pc s why t tr :
  run_at fuel rt hs code tick pc s = Some (why,t,tr) ->
  observe_at fuel rt hs code tick pc s = tr.
Proof.
  revert tick pc s tr. induction fuel as [|k IH]; [intros; discriminate|].
  intros tick pc s tr. cbn [run_at observe_at].
  destruct (nth_error code pc) as [[[|name]| |op suffix args|]|]; try discriminate.
  - exact (IH tick (S pc) s tr).
  - destruct (procedure_step _ _ _ _) as [[[dst|reason] u]|]; [| |discriminate].
    + destruct (next_pc code pc dst) as [next|]; [|discriminate].
      destruct (run_at _ _ _ _ _ _ _) as [[[last v] tail]|] eqn:Rest; [|discriminate].
      intro Run. injection Run as -> -> <-. now rewrite (IH (S tick) next u tail Rest).
    + intro Run. now injection Run as _ _ <-.
Qed.

Theorem finished_trace fuel rt hs entry code s why t tr :
  run_loop fuel rt hs entry code s = Some (why,t,tr) ->
  loop_trace rt hs entry code s tr.
Proof.
  unfold run_loop. destruct (unique_labels code); [|discriminate].
  destruct (label_pc code entry) as [pc|] eqn:Start; [|discriminate].
  intro Run. exists pc. split; [exact Start|].
  rewrite <- (observe_finished _ _ _ _ _ _ _ _ _ _ Run). apply observe_at_path.
Qed.
