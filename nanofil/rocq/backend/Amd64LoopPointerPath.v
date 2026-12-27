(** A region of instructions can contain branches. To carry a
    checked pointer through such a region, we follow the trace
    to the instruction that uses the pointer. The instruction
    itself may overwrite the register that holds the address.

    We require the prefix to preserve the value and the suffix
    to contain no jumps. A visit to the transfer therefore
    cannot have executed the suffix on the way there. *)

From Stdlib Require Import List ZArith Bool Lia.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64Labels
  Amd64Procedure Amd64ProcedureFlow Amd64ProcedureLoop Amd64LoopTrace Amd64LoopPredecessor
  Amd64LoopGuard Amd64LoopPointerEntry.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Consecutive events

    A label consumes one line and contributes no instruction
    to the trace. The next instruction after a fallthrough
    can therefore have a larger index than the next line. *)

Local Lemma first_position rt hs code tick start s tr pc out :
  observes rt hs code tick start s tr ->
  nth_error tr 0 = Some (Z.of_nat pc,out) -> start <= pc.
Proof.
  intro Run. induction Run; intro Seen.
  - discriminate.
  - specialize (IHRun Seen). lia.
  - injection Seen as Index _. lia.
  - injection Seen as Index _. lia.
Qed.

Lemma prior_position rt hs code tick start s tr n pc out :
  observes rt hs code tick start s tr ->
  nth_error tr (S n) = Some (Z.of_nat pc,out) ->
  exists prev input op suffix args,
    nth_error tr n = Some (Z.of_nat prev,input) /\
    nth_error code prev = Some (Ins op suffix args) /\
    (branch_target (Ins op suffix args) = None -> prev < pc).
Proof.
  intro Run. revert n.
  induction Run as [|tick start s name tr At Path IH
    |tick start s op suffix args action v At Step
    |tick start s op suffix args dst v next tail At Step Next Path IH]; intros n Seen.
  - discriminate.
  - exact (IH n Seen).
  - destruct n; discriminate.
  - destruct n as [|n].
    + exists start,v,op,suffix,args. split; [reflexivity|]. split; [exact At|].
      intro Straight. destruct dst as [target|].
      * rewrite (procedure_target _ _ _ _ _ _ Step) in Straight. discriminate.
      * injection Next as <-. exact (first_position _ _ _ _ _ _ _ _ _ Path Seen).
    + exact (IH n Seen).
Qed.

Lemma loop_prior_position rt hs entry code s tr n pc out :
  loop_trace rt hs entry code s tr ->
  nth_error tr (S n) = Some (Z.of_nat pc,out) ->
  exists prev input op suffix args,
    nth_error tr n = Some (Z.of_nat prev,input) /\
    nth_error code prev = Some (Ins op suffix args) /\
    (branch_target (Ins op suffix args) = None -> prev < pc).
Proof.
  intros (start & Entry & Path). eapply prior_position. exact Path.
Qed.

(** ## Carrying a value through the prefix

    We select the part of the machine state that an instruction
    must preserve. A branch may skip some of the prefix or visit
    it more than once. We only need preservation for the steps
    that actually ran. *)

Definition preserves {A} (value : machine -> A) l :=
  forall rt h s action t, procedure_step rt h l s = Some (action,t) -> value t = value s.

Definition straight l := branch_target l = None.

Lemma within_piece code lo body pc l :
  placed_at code lo body -> lo <= pc < lo + List.length body ->
  nth_error code pc = Some l -> In l body.
Proof.
  intros Placed Inside At.
  destruct (nth_error body (pc - lo)) as [m|] eqn:Here.
  - specialize (Placed _ _ Here). replace (lo + (pc - lo)) with pc in Placed by lia.
    rewrite At in Placed. injection Placed as <-. now apply nth_error_In in Here.
  - apply nth_error_None in Here. lia.
Qed.

(** We restrict assumptions about the runtime to steps that
    actually occur during the visit. The interval ends just
    before the event at [finish]. *)
Definition executed (code : list line) s tr start finish l u :=
  exists tick pc out,
    start <= tick < finish /\ nth_error tr tick = Some (Z.of_nat pc,out) /\
    nth_error code pc = Some l /\ u = at_event s tr tick.

(** A runtime can promise to preserve a property whenever
    one of its helpers returns. We only need the property
    to hold before each step to carry it to the next. *)
Definition carries rt (active : line -> machine -> Prop) (P : machine -> Prop) l :=
  forall h s action t, procedure_step rt h l s = Some (action,t) -> active l s -> P s -> P t.

Definition no_jump l :=
  forall rt h s action t, procedure_step rt h l s = Some (action,t) -> branch_target l = None.

Lemma through_invariant (P : machine -> Prop) rt hs entry code s tr
    lo prefix tail k first n pc out :
  let limit := lo + List.length prefix in
  let hi := limit + List.length tail in
  loop_trace rt hs entry code s tr ->
  placed_at code lo (prefix ++ tail) ->
  Forall (carries rt (executed code s tr k n) P) prefix -> Forall no_jump tail ->
  k <= n -> nth_error tr k = Some (Z.of_nat lo,first) ->
  stays_inside lo hi tr (S k) n -> pc <= limit ->
  nth_error tr n = Some (Z.of_nat pc,out) ->
  P (at_event s tr k) -> P (at_event s tr n).
Proof.
  intros limit hi Run Placed Keep Straight Before First.
  assert (Front : placed_at code lo prefix).
  { intros i l Line. apply Placed. rewrite nth_error_app1; [exact Line|].
    apply nth_error_Some. now rewrite Line. }
  assert (Back : placed_at code limit tail).
  { intros i l Line. unfold limit. rewrite <- Nat.add_assoc. apply Placed.
    rewrite nth_error_app2 by lia. now rewrite Nat.add_comm, Nat.add_sub. }
  remember n as finish in Keep. assert (Bound : n <= finish) by lia. clear Heqfinish.
  revert pc out Bound. induction Before as [|n Earlier IH]; intros pc out Bound Stay End Seen; [auto|].
  destruct (loop_prior_position _ _ _ _ _ _ _ _ _ Run Seen)
    as (prev & input & op & suffix & args & Prev & Line & Order).
  destruct (loop_event_step _ _ _ _ _ _ _ _ _ _ _ _ Run Prev Line) as [action Step].
  assert (Range : lo <= prev < hi).
  { destruct (Nat.eq_dec k n) as [->|Other].
    - rewrite First in Prev. injection Prev as Index _. unfold hi, limit in *.
      pose proof (Stay _ _ _ (conj (le_n_S _ _ Earlier) (Nat.le_refl _)) Seen). lia.
    - specialize (Stay n _ _ ltac:(lia) Prev). lia. }
  assert (Early : prev < limit).
  { destruct (Nat.lt_ge_cases prev limit) as [Yes|No]; [exact Yes|].
    rewrite Forall_forall in Straight. specialize (Straight _ (within_piece _ _ _ _ _ Back
      (conj No (proj2 Range)) Line)). specialize (Order (Straight _ _ _ _ _ Step)). lia. }
  rewrite Forall_forall in Keep. specialize (Keep _ (within_piece _ _ _ _ _ Front
    (conj (proj1 Range) Early) Line)).
  unfold at_event. rewrite (state_after_event _ _ _ _ _ Prev). intro Init. apply (Keep _ _ _ _ Step).
  { exists n,prev,input. split; [lia|]. exact (conj Prev (conj Line eq_refl)). }
  apply (IH prev input); [lia| |lia|exact Prev|exact Init].
  intros j i u Between. apply Stay. lia.
Qed.

(** A value that stays unchanged gives an invariant by
    comparison with its value at entry. *)
Lemma through_prefix {A} (value : machine -> A) rt hs entry code s tr
    lo prefix tail k first n pc out :
  let limit := lo + List.length prefix in
  let hi := limit + List.length tail in
  loop_trace rt hs entry code s tr ->
  placed_at code lo (prefix ++ tail) ->
  Forall (preserves value) prefix -> Forall straight tail ->
  k <= n -> nth_error tr k = Some (Z.of_nat lo,first) ->
  stays_inside lo hi tr (S k) n -> pc <= limit ->
  nth_error tr n = Some (Z.of_nat pc,out) ->
  value (at_event s tr n) = value (at_event s tr k).
Proof.
  intros limit hi Run Placed Keep Straight Before First Stay End Seen.
  refine (through_invariant (fun t => value t = value (at_event s tr k))
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Placed _ _ Before First Stay End Seen eq_refl).
  - rewrite Forall_forall in *. intros l Member h u action t Step _ Eq.
    rewrite (Keep l Member _ _ _ _ _ Step). exact Eq.
  - rewrite Forall_forall in *. intros l Member rt' h u action t Step.
    exact (Straight l Member).
Qed.
