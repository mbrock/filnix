(** A region of instructions can contain branches. To carry a
    checked pointer through such a region, we follow the trace
    to the instruction that uses the pointer. The instruction
    itself may overwrite the register that holds the address.

    We require the prefix to preserve the value and the suffix
    to contain no jumps. A visit to the transfer therefore
    cannot have executed the suffix on the way there. *)

From Stdlib Require Import List ZArith Bool Lia.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64Labels
  Amd64Procedure Amd64ProcedureFlow Amd64ProcedureLoop Amd64LoopPredecessor
  Amd64LoopGuard Amd64LoopPointerEntry.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Consecutive events

    A label consumes one line and contributes no instruction
    to the trace. The next instruction after a fallthrough
    can therefore have a larger index than the next line. *)

Local Lemma first_position fuel rt hs code tick start s why t tr pc out :
  run_at fuel rt hs code tick start s = Some (why,t,tr) ->
  nth_error tr 0 = Some (Z.of_nat pc,out) -> start <= pc.
Proof.
  revert start. induction fuel as [|fuel IH]; intros start; [discriminate|].
  cbn [run_at]. destruct (nth_error code start) as [[[]| |op suffix args|]|]; try discriminate.
  - intros Run Seen. specialize (IH (S start) Run Seen). lia.
  - destruct (procedure_step _ _ _ _) as [[[dst|exit] u]|]; [| |discriminate].
    + destruct (next_pc _ _ _); [|discriminate].
      destruct (run_at _ _ _ _ _ _ _) as [[[reason final] tail]|]; [|discriminate].
      intro Run. injection Run as _ _ <-. intro Seen. injection Seen as Index _. lia.
    + intro Run. injection Run as _ _ <-. intro Seen. injection Seen as Index _. lia.
Qed.

Lemma prior_position fuel rt hs code tick start s why t tr n pc out :
  run_at fuel rt hs code tick start s = Some (why,t,tr) ->
  nth_error tr (S n) = Some (Z.of_nat pc,out) ->
  exists prev input op suffix args,
    nth_error tr n = Some (Z.of_nat prev,input) /\
    nth_error code prev = Some (Ins op suffix args) /\
    (branch_target (Ins op suffix args) = None -> prev < pc).
Proof.
  revert start tick s tr n. induction fuel as [|fuel IH]; [intros; discriminate|].
  intros start tick s tr n. cbn [run_at].
  destruct (nth_error code start) as [[[]| |op suffix args|]|] eqn:At; try discriminate.
  - exact (IH (S start) tick s tr n).
  - destruct (procedure_step _ _ _ _) as [[[dst|exit] v]|] eqn:Step; [| |discriminate].
    + destruct (next_pc _ _ _) as [next|] eqn:Next; [|discriminate].
      destruct (run_at _ _ _ _ _ _ _) as [[[reason final] tail]|] eqn:Rest; [|discriminate].
      intro Run. injection Run as -> -> <-. destruct n as [|n].
      * intro Seen. exists start, v, op, suffix, args. split; [reflexivity|]. split; [exact At|].
        intro Straight. destruct dst as [target|].
        -- rewrite (procedure_target _ _ _ _ _ _ Step) in Straight. discriminate.
        -- injection Next as <-. exact (first_position _ _ _ _ _ _ _ _ _ _ _ _ Rest Seen).
      * exact (IH next (S tick) v tail n Rest).
    + intro Run. injection Run as _ _ <-. destruct n; discriminate.
Qed.

Lemma loop_prior_position fuel rt hs entry code s why t tr n pc out :
  run_loop fuel rt hs entry code s = Some (why,t,tr) ->
  nth_error tr (S n) = Some (Z.of_nat pc,out) ->
  exists prev input op suffix args,
    nth_error tr n = Some (Z.of_nat prev,input) /\
    nth_error code prev = Some (Ins op suffix args) /\
    (branch_target (Ins op suffix args) = None -> prev < pc).
Proof.
  unfold run_loop. destruct (unique_labels code); [|discriminate].
  destruct (label_pc code entry); [apply prior_position|discriminate].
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

Lemma through_prefix {A} (value : machine -> A) fuel rt hs entry code s why t tr
    lo prefix tail k first n pc out :
  let limit := lo + List.length prefix in
  let hi := limit + List.length tail in
  run_loop fuel rt hs entry code s = Some (why,t,tr) ->
  placed_at code lo (prefix ++ tail) ->
  Forall (preserves value) prefix -> Forall straight tail ->
  k <= n -> nth_error tr k = Some (Z.of_nat lo,first) ->
  stays_inside lo hi tr (S k) n -> pc <= limit ->
  nth_error tr n = Some (Z.of_nat pc,out) ->
  value (at_event s tr n) = value (at_event s tr k).
Proof.
  intros limit hi Run Placed Keep Straight Before First.
  assert (Front : placed_at code lo prefix).
  { intros i l Line. apply Placed. rewrite nth_error_app1; [exact Line|].
    apply nth_error_Some. now rewrite Line. }
  assert (Back : placed_at code limit tail).
  { intros i l Line. unfold limit. rewrite <- Nat.add_assoc. apply Placed.
    rewrite nth_error_app2 by lia. now rewrite Nat.add_comm, Nat.add_sub. }
  revert pc out. induction Before as [|n Earlier IH]; intros pc out Stay End Seen; [reflexivity|].
  destruct (loop_prior_position _ _ _ _ _ _ _ _ _ _ _ _ Run Seen)
    as (prev & input & op & suffix & args & Prev & Line & Order).
  assert (Range : lo <= prev < hi).
  { destruct (Nat.eq_dec k n) as [->|Other].
    - rewrite First in Prev. injection Prev as Index _. unfold hi, limit in *.
      pose proof (Stay _ _ _ (conj (le_n_S _ _ Earlier) (Nat.le_refl _)) Seen). lia.
    - specialize (Stay n _ _ ltac:(lia) Prev). lia. }
  assert (Early : prev < limit).
  { destruct (Nat.lt_ge_cases prev limit) as [Yes|No]; [exact Yes|].
    rewrite Forall_forall in Straight. specialize (Straight _ (within_piece _ _ _ _ _ Back
      (conj No (proj2 Range)) Line)). specialize (Order Straight). lia. }
  rewrite Forall_forall in Keep. specialize (Keep _ (within_piece _ _ _ _ _ Front
    (conj (proj1 Range) Early) Line)).
  destruct (loop_event_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Prev Line) as [action Step].
  unfold at_event. rewrite (state_after_event _ _ _ _ _ Prev), (Keep _ _ _ _ _ Step).
  apply (IH prev input); [|lia|exact Prev].
  intros j i u Between. apply Stay. lia.
Qed.
