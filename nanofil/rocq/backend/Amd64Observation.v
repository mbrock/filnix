(** We prove a trace property by checking it at each
    instruction. The statement says which events the
    machine has produced on arrival and which events it
    produces next. A label leaves the events unchanged.

    We let a client choose what it wants to observe.
    For example, a client can record the direction, address
    and width of each payload access. The events use the
    state immediately before the instruction. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Labels Amd64Machine Amd64Procedure Amd64ProcedureLoop
  Amd64LoopAttempt Amd64LoopTrace Amd64ProcedureFlow.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Section Observations.
Context {event : Type}.
Variable observe : nat -> machine -> list event.

Fixpoint projected (s : machine) (trace : procedure_trace) :=
  match trace with
  | [] => []
  | (index,t) :: rest => observe (Z.to_nat index) s ++ projected t rest
  end.

Variable history : nat -> nat -> machine -> list event.
Variable answer : procedure_exit -> list event -> Prop.

Definition history_step rt hs entry code s :=
  forall tick pc v, arrives rt hs entry code s tick pc v ->
    (forall name, nth_error code pc = Some (Label (LSym name)) ->
      history tick pc v = history tick (S pc) v) /\
    forall name suffix args act t,
      nth_error code pc = Some (Ins name suffix args) ->
      procedure_step rt (hs tick pc) (Ins name suffix args) v = Some (act,t) ->
      let events := history tick pc v ++ observe pc v in
      match act with
      | Continue dst =>
          forall next, next_pc code pc dst = Some next ->
            events = history (S tick) next t
      | Stop why => answer why events
      end.

(** ## Replaying a completed run

    The runner stores an instruction counter and the
    resulting machine for each step. We carry the preceding
    machine through the trace and account for every step. *)

Lemma project_at rt hs entry code s fuel tick pc v why t tr :
  history_step rt hs entry code s ->
  arrives rt hs entry code s tick pc v ->
  run_at fuel rt hs code tick pc v = Some (why,t,tr) ->
  answer why (history tick pc v ++ projected v tr).
Proof.
  intros Steps. revert tick pc v tr.
  induction fuel as [|fuel IH]; intros tick pc v tr Seen Run; [discriminate|].
  destruct (Steps tick pc v Seen) as [LabelStep InsStep].
  cbn [run_at] in Run.
  destruct (nth_error code pc) as [[tag|dir|name suffix args|other]|] eqn:Here;
    try discriminate.
  - destruct tag as [|name]; [discriminate|].
    rewrite (LabelStep _ eq_refl).
    exact (IH _ _ _ _ (ArriveLabel _ _ _ _ _ _ _ _ _ Seen Here) Run).
  - destruct (procedure_step _ _ _ _) as [[[dst|stop] u]|] eqn:Step; [| |discriminate].
    + destruct (next_pc _ _ _) as [next|] eqn:Next; [|discriminate].
      destruct (run_at _ _ _ _ _ _ _) as [[[out final] tail]|] eqn:Rest; [|discriminate].
      injection Run as <- <- <-. cbn [projected]. rewrite Nat2Z.id, app_assoc.
      rewrite (InsStep _ _ _ _ _ eq_refl Step next Next).
      exact (IH _ _ _ _ (ArriveNext _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seen Here Step Next) Rest).
    + injection Run as <- <- <-. cbn [projected]. rewrite Nat2Z.id, app_nil_r.
      exact (InsStep _ _ _ _ _ eq_refl Step).
Qed.

Definition empty_history entry code s :=
  forall start, label_pc code entry = Some start -> history 0 start s = [].

Theorem project_run rt hs entry code s fuel why t tr :
  empty_history entry code s ->
  history_step rt hs entry code s ->
  run_loop fuel rt hs entry code s = Some (why,t,tr) ->
  answer why (projected s tr).
Proof.
  intros Empty Steps Run. unfold run_loop in Run.
  destruct (unique_labels code); [|discriminate].
  destruct (label_pc code entry) as [start|] eqn:Entry; [|discriminate].
  pose proof (project_at _ _ _ _ _ _ _ _ _ _ _ _ Steps
    (ArriveEntry _ _ _ _ _ _ Entry) Run) as Done.
  now rewrite (Empty _ Entry) in Done.
Qed.

(** ## Stopping before an attempted instruction

    The runner can also fail to produce a complete trace.
    We construct the actual prefix that led to a visit,
    with its length, final state and projected events.
    The client can add the attempted operation separately. *)

Lemma project_append s tr pc t :
  projected s (tr ++ [(Z.of_nat pc,t)]) =
    projected s tr ++ observe pc (state_after s tr).
Proof.
  revert s. induction tr as [|[i u] tr IH]; intro s.
  - cbn [app projected state_after]. now rewrite Nat2Z.id, app_nil_r.
  - cbn [app projected state_after]. now rewrite IH, app_assoc.
Qed.

Theorem project_arrival rt hs entry code s tick pc v :
  empty_history entry code s ->
  history_step rt hs entry code s ->
  arrives rt hs entry code s tick pc v ->
  exists tr, List.length tr = tick /\ state_after s tr = v /\
    projected s tr = history tick pc v /\
    forall rest, observes rt hs code tick pc v rest ->
      loop_trace rt hs entry code s (tr ++ rest).
Proof.
  intros Empty Steps Seen.
  induction Seen as [pc Entry|n pc u name Seen IH At|
    n pc u op suffix args dst v next Seen IH At Step Next].
  - exists []. split; [reflexivity|]. split; [reflexivity|].
    split; [symmetry; exact (Empty _ Entry)|]. intros rest More. exists pc. auto.
  - destruct IH as (tr & Len & State & Project & More).
    exists tr. split; [exact Len|]. split; [exact State|].
    split; [now rewrite Project, (proj1 (Steps _ _ _ Seen) _ At)|].
    intros rest Path. apply More. eapply ObserveLabel; eassumption.
  - destruct IH as (tr & Len & State & Project & More).
    exists (tr ++ [(Z.of_nat pc,v)]). split.
    + rewrite length_app, Len. cbn. lia.
    + split.
      * clear More Len State Project Seen Empty Steps. revert s.
        induction tr as [|[i w] tr IH]; intro s; [reflexivity|apply IH].
      * split.
        -- rewrite project_append, State, Project.
           exact (proj2 (Steps _ _ _ Seen) _ _ _ _ _ At Step _ Next).
        -- intros rest Path. rewrite <- app_assoc. apply More.
           eapply ObserveNext; eassumption.
Qed.

End Observations.
