(** We prove that a [[check]] has the same effect inside a
    procedure as it does in isolation. We keep the indices and
    states of the instructions that actually ran. A rejected
    access must leave a gap in that trace, even when the load
    would have read mapped bytes and left memory unchanged. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Layout EmitInst Amd64Machine Amd64Checks
  Amd64Flow Amd64Access Amd64Guarded Amd64Procedure.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Running a prefix

    The procedure can return or stop at a reporter after a
    sequence of instructions. We leave that continuation open,
    even when it would fault. We record an event only for an
    instruction that the processor actually executed. *)

Definition prepend_trace (before : procedure_trace) (out : procedure_result) :=
  match out with
  | Some (why,t,after) => Some (why,t,before ++ after)
  | None => None
  end.

Definition past (i : Z) (ls : list line) := i + Z.of_nat (List.length ls).

Definition inside (i limit : Z) (events : procedure_trace) :=
  forall j t, In (j,t) events -> i <= j < limit.

Definition runs_to rt hs i ls target s dst u events :=
  inside i (past i ls) events /\
  forall rest,
    run_from rt hs (ls ++ rest) i target s =
    prepend_trace events (run_from rt (advance hs ls) rest (past i ls) dst u).

Local Lemma inside_later i l ls events :
  inside (i+1) (past (i+1) ls) events ->
  inside i (past i (l :: ls)) events.
Proof.
  unfold inside, past. cbn [List.length]. rewrite Nat2Z.inj_succ.
  intros Bound j t Member. specialize (Bound _ _ Member). lia.
Qed.

Local Lemma next_line i l ls :
  past i (l :: ls) = past (i+1) ls.
Proof.
  unfold past. cbn [List.length]. rewrite Nat2Z.inj_succ. lia.
Qed.

(** The two interpreters share most instructions. The procedure
    also recognizes stack operations and certain calls that stop
    the run. We check that a sequence uses the shared behavior
    at each line before transferring a result. *)
Definition shared_line l :=
  forall rt h s,
    procedure_step rt h l s =
    match flow_step rt h l s with
    | Some (dst,t,[]) => Some (Continue dst,t)
    | _ => None
    end.

Lemma shared_guard cx side n rights al :
  Forall shared_line (guard_lines cx side n rights al).
Proof.
  unfold guard_lines. destruct side as [[]|];
    cbn [aligned_check heap_check access_check upper_check ck_size ck_align ck_write].
  all: cbv beta iota zeta delta [access_check upper_check write_check align_check ck_align ck_write ck_size].
  all: repeat match goal with
       | |- context [if ?c then _ else _] => destruct c
       end; repeat first [apply Forall_nil | apply Forall_cons]; intros rt h s; reflexivity.
Qed.

Local Lemma record_none tr out dst u :
  record_calls tr out = Some (dst,u,[]) -> tr = [] /\ out = Some (dst,u,[]).
Proof.
  destruct tr as [|a tr]; [rewrite record_empty; auto|].
  destruct out as [[[d s] calls]|]; discriminate.
Qed.

Definition instruction_trace l i t (events : procedure_trace) :=
  match l with
  | Ins _ _ _ => (i,t) :: events
  | _ => events
  end.

Local Lemma next_event i l ls u events :
  inside (i+1) (past (i+1) ls) events ->
  inside i (past i (l :: ls)) (instruction_trace l i u events).
Proof.
  intros Bound. pose proof (inside_later i l ls events Bound) as Old.
  destruct l; try exact Old.
  intros j v [Here|After].
  - injection Here as <- <-. rewrite next_line. unfold past. lia.
  - exact (Old _ _ After).
Qed.

Fixpoint state_after (s : machine) (events : procedure_trace) :=
  match events with
  | [] => s
  | (_,t) :: rest => state_after t rest
  end.

Local Lemma advance_state rt h l s dst t i events :
  procedure_step rt h l s = Some (Continue dst,t) ->
  state_after s (instruction_trace l i t events) = state_after t events.
Proof.
  destruct l as [[|label]|m|op suffix args|d];
    [discriminate| |discriminate|reflexivity|discriminate].
  intro Step. injection Step as _ <-. reflexivity.
Qed.

Lemma forward_procedure rt hs ls target s dst u i :
  Forall shared_line ls ->
  forward rt hs ls target s = Some (dst,u,[]) ->
  exists events, runs_to rt hs i ls target s dst u events /\ state_after s events = u.
Proof.
  intros Shared. revert hs target s i. induction Shared as [|l ls Line Rest IH].
  - intros hs target s i Run. injection Run as <- <-.
    exists []. split; [|reflexivity]. split; [intros j v []|]. intro rest.
    unfold past. cbn [List.length Z.of_nat app advance]. rewrite Z.add_0_r.
    destruct (run_from _ _ _ _ _ _) as [[[why t] tr]|]; reflexivity.
  - intros hs target s i Run. cbn [forward] in Run.
    destruct target as [label|].
    + destruct (IH _ _ _ (i+1) Run) as [events [[Bound Later] End]].
      exists events. split; [|exact End]. split; [now apply inside_later|].
      intro rest. cbn [app run_from]. rewrite Later, next_line. reflexivity.
    + destruct (flow_step rt (hs O) l s) as [[[next t] tr]|] eqn:Step; [|discriminate].
      apply record_none in Run as [-> Run].
      destruct (IH _ _ _ (i+1) Run) as [events [[Bound Later] End]].
      exists (instruction_trace l i t events). split.
      2: { rewrite (advance_state rt (hs O) l s next t i events); [exact End|].
           now rewrite Line, Step. }
      split; [now apply next_event|].
      intro rest. cbn [app run_from]. rewrite Line, Step, Later, next_line.
      change (advance hs (l :: ls)) with (advance (fun k => hs (S k)) ls).
      destruct (run_from _ _ _ _ _ _) as [[[why v] trace]|]; destruct l; reflexivity.
Qed.

(** ## Skipping the access

    A failed check transfers control to a handler after the
    access. The search for that handler advances over the
    entire access without adding a single event. *)

Lemma skip_lines rt hs ls rest i dst s :
  avoids dst ls = true ->
  run_from rt hs (ls ++ rest) i (Some dst) s =
    run_from rt (advance hs ls) rest (past i ls) (Some dst) s.
Proof.
  unfold avoids. revert hs i. induction ls as [|l ls IH]; intros hs i Clear.
  - unfold past. cbn [List.length Z.of_nat]. now rewrite Z.add_0_r.
  - apply andb_true_iff in Clear as [Head Tail].
    assert (K : seek dst l = Some dst).
    { destruct l as [[]| | |]; try reflexivity.
      apply negb_true_iff in Head. unfold seek. now rewrite Head. }
    cbn [app run_from]. rewrite K, next_line. now apply IH.
Qed.

Lemma trace_from rt hs ls i target s why t events :
  run_from rt hs ls i target s = Some (why,t,events) ->
  inside i (past i ls) events.
Proof.
  revert hs i target s events. induction ls as [|l ls IH]; [discriminate|].
  intros hs i target s events Run. cbn [run_from] in Run.
  destruct target as [label|].
  - apply inside_later. eapply IH; eassumption.
  - destruct (procedure_step rt (hs O) l s) as [[[dst|exit] v]|] eqn:Step;
      [| |discriminate].
    + destruct (run_from _ _ _ _ _ _) as [[[reason u] rest]|] eqn:Later.
      * assert (Result : reason = why /\ u = t /\ events = instruction_trace l i v rest).
        { destruct l; injection Run as -> -> <-; repeat split. }
        destruct Result as [-> [-> ->]]. apply next_event. eapply IH; eassumption.
      * destruct l; discriminate.
    + injection Run as _ _ <-. intros j v' [Here|[]].
      injection Here as <- <-. rewrite next_line. unfold past. lia.
Qed.

(** Once the guard jumps out, all earlier events precede
    the raw instruction sequence. All later ones follow it.
    The skipped sequence may contain internal labels and calls. *)
Definition silent_between (lo hi : Z) (events : procedure_trace) :=
  forall j t, In (j,t) events -> j < lo \/ hi <= j.

Lemma skipped_interval rt hs i ls target s dst u before raw rest why t tr :
  runs_to rt hs i ls target s (Some dst) u before ->
  avoids dst raw = true ->
  run_from rt hs (ls ++ raw ++ rest) i target s = Some (why,t,tr) ->
  silent_between (past i ls) (past (past i ls) raw) tr.
Proof.
  intros [Bound Prefix] Clear Run. rewrite Prefix in Run.
  rewrite skip_lines in Run by exact Clear.
  destruct (run_from _ _ _ _ _ _) as [[[reason v] trace]|] eqn:After; [|discriminate].
  injection Run as -> -> <-. intros j w Member. apply in_app_or in Member as [Old|New].
  - left. exact (proj2 (Bound _ _ Old)).
  - right. exact (proj1 (trace_from _ _ _ _ _ _ _ _ _ After _ _ New)).
Qed.

Lemma skipped_replacement rt hs i ls target s dst u before raw other rest :
  runs_to rt hs i ls target s (Some dst) u before ->
  avoids dst raw = true -> avoids dst other = true ->
  List.length raw = List.length other ->
  run_from rt hs (ls ++ raw ++ rest) i target s =
    run_from rt hs (ls ++ other ++ rest) i target s.
Proof.
  intros [_ Prefix] First Second Size. rewrite !Prefix.
  rewrite !skip_lines by assumption. unfold past, advance. now rewrite Size.
Qed.

(** ## Cutting a complete trace

    Each event gives the state after its instruction. The
    state just before a guard is therefore the last state at a
    smaller index, or the initial state if there was no such
    instruction. A jump over the guard can leave a pending
    target at this cut. *)

Fixpoint before_line (i : Z) (s : machine) (events : procedure_trace) :=
  match events with
  | [] => s
  | (j,t) :: rest => if j <? i then before_line i t rest else s
  end.

Local Lemma before_start i s events limit :
  inside i limit events -> before_line i s events = s.
Proof.
  destruct events as [|[j u] tail]; [reflexivity|].
  intros Bound. specialize (Bound _ _ (or_introl eq_refl)).
  cbn [before_line]. destruct (j <? i) eqn:Test; [apply Z.ltb_lt in Test; lia|reflexivity].
Qed.

Lemma split_procedure rt hs pre ls i target s why t tr :
  run_from rt hs (pre ++ ls) i target s = Some (why,t,tr) ->
  inside i (past i pre) tr \/
  exists before after dst,
    tr = before ++ after /\ inside i (past i pre) before /\
    run_from rt (advance hs pre) ls (past i pre) dst (before_line (past i pre) s tr)
      = Some (why,t,after).
Proof.
  revert hs i target s tr. induction pre as [|l pre IH]; intros hs i target s tr Run.
  - right. exists [],tr,target. split; [reflexivity|].
    split; [intros j v []|]. unfold past. cbn [List.length Z.of_nat].
    rewrite Z.add_0_r, (before_start _ s _ _ (trace_from _ _ _ _ _ _ _ _ _ Run)). exact Run.
  - cbn [app run_from] in Run. destruct target as [label|].
    + destruct (IH _ _ _ _ _ Run) as [Bound|(before & after & dst & -> & Bound & Later)].
      * left. now apply inside_later.
      * right. exists before,after,dst. split; [reflexivity|].
        split; [now apply inside_later|]. now rewrite next_line.
    + destruct l as [[|label]|m|op suffix args|d];
        [discriminate| |discriminate| |discriminate].
      * destruct (IH _ _ None s _ Run) as [Bound|(before & after & dst & -> & Bound & Later)].
        -- left. now apply inside_later.
        -- right. exists before,after,dst. split; [reflexivity|].
           split; [now apply inside_later|]. now rewrite next_line.
      * destruct (procedure_step rt (hs O) (Ins op suffix args) s)
          as [[[dst|exit] u]|] eqn:Step; [| |discriminate].
        -- destruct (run_from _ _ _ _ _ _) as [[[reason v] events]|] eqn:Tail; [|discriminate].
           injection Run as -> -> <-.
           destruct (IH _ _ _ _ _ Tail) as [Bound|(before & after & dest & -> & Bound & Later)].
           ++ left. exact (next_event i (Ins op suffix args) pre u events Bound).
           ++ right. exists ((i,u)::before),after,dest. split; [reflexivity|].
              split; [exact (next_event i (Ins op suffix args) pre u before Bound)|].
              rewrite next_line. cbn [before_line].
              assert (Soon : (i <? past (i+1) pre) = true) by
                (apply Z.ltb_lt; unfold past; lia).
              now rewrite Soon.
        -- injection Run as _ _ <-. left. intros j v [Here|[]].
           injection Here as <- <-. rewrite next_line. unfold past. lia.
Qed.

Lemma past_monotone i ls : i <= past i ls.
Proof. unfold past. lia. Qed.

Lemma past_app i pre body : past i (pre ++ body) = past (past i pre) body.
Proof. unfold past. rewrite List.length_app, Nat2Z.inj_add. lia. Qed.

Lemma before_append i j lower s earlier later :
  inside lower i earlier -> inside i j later ->
  before_line i s (earlier ++ later) = state_after s earlier.
Proof.
  intros Bound After. revert s. induction earlier as [|[k t] earlier IH]; intro s.
  - exact (before_start _ s _ _ After).
  - assert (Lt : (k <? i) = true) by
      (apply Z.ltb_lt; exact (proj2 (Bound _ _ (or_introl eq_refl)))).
    cbn [before_line state_after app]. rewrite Lt. apply IH.
    intros x u Member. exact (Bound _ _ (or_intror Member)).
Qed.

Lemma executed_prefix rt hs i ls s u events rest why v tr :
  runs_to rt hs i ls None s None u events ->
  state_after s events = u ->
  run_from rt hs (ls ++ rest) i None s = Some (why,v,tr) ->
  before_line (past i ls) s tr = u /\
  exists later, tr = events ++ later /\
    run_from rt (advance hs ls) rest (past i ls) None u = Some (why,v,later).
Proof.
  intros [Bound Prefix] End Run. rewrite Prefix in Run.
  destruct (run_from _ _ _ _ _ _) as [[[reason t] later]|] eqn:After; [|discriminate].
  injection Run as -> -> <-. split; [|exists later; now split].
  rewrite (before_append _ _ _ _ _ _ Bound (trace_from _ _ _ _ _ _ _ _ _ After)). exact End.
Qed.
