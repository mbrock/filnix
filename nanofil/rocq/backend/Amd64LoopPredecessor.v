(** A jump can enter a loop more than once, but it can only land
    just after a label. If the preceding line is an instruction,
    reaching the next line means the machine just executed that
    instruction and fell through.

    We locate that execution in the trace and recover its input
    state. Each visit uses its own choices of undefined flags,
    even when two visits have the same program counter. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Backend Require Import Asm Layout Amd64Labels Amd64Machine Amd64Flow Amd64Procedure
  Amd64ProcedureFlow Amd64ProcedureLoop.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Where a branch can land

    Both the entry point and the target of a taken branch are
    symbolic labels. The runner resumes one line beyond the
    label it finds, independently of the direction of the jump. *)

Lemma label_pc_source code target pc :
  label_pc code target = Some pc ->
  exists i, pc = S i /\ nth_error code i = Some (Label (LSym target)).
Proof.
  revert pc. induction code as [|l code IH]; intros pc Found; [discriminate|].
  cbn [label_pc] in Found.
  destruct (Amd64ProcedureLoop.seek_cases target l) as [Miss|[Label Hit]].
  - rewrite Miss in Found.
    destruct (label_pc code target) as [next|] eqn:Next; [|discriminate].
    injection Found as <-. destruct (IH next eq_refl) as [i [-> At]].
    exists (S i). now split.
  - rewrite Hit in Found. injection Found as <-. exists 0. now subst l.
Qed.

Lemma no_label_inside code target pc op suffix args :
  nth_error code pc = Some (Ins op suffix args) ->
  label_pc code target <> Some (S pc).
Proof.
  intros At Jump. destruct (label_pc_source _ _ _ Jump) as [i [Eq Here]].
  injection Eq as <-. congruence.
Qed.

(** ## The input of an event

    A trace records the output of each instruction and skips
    labels. The outputs of the first n events therefore determine
    the state in which event n executes. *)

Lemma run_at_event_step fuel rt hs code tick start s why t trace n pc out op suffix args :
  run_at fuel rt hs code tick start s = Some (why,t,trace) ->
  nth_error trace n = Some (Z.of_nat pc,out) ->
  nth_error code pc = Some (Ins op suffix args) ->
  exists action, procedure_step rt (hs (tick+n) pc) (Ins op suffix args)
    (state_after s (firstn n trace)) = Some (action,out).
Proof.
  revert tick start s trace n. induction fuel as [|fuel IH]; [intros; discriminate|].
  intros tick start s trace n. cbn [run_at].
  destruct (nth_error code start) as [l|] eqn:At; [|discriminate].
  destruct l as [[|label]|m|f size operands|d]; try discriminate.
  - exact (IH tick (S start) s trace n).
  - destruct (procedure_step rt _ _ _) as [[[dst|exit] v]|] eqn:Step; [| |discriminate].
    + destruct (next_pc _ _ _) as [next|]; [|discriminate].
      destruct (run_at _ _ _ _ _ _ _) as [[[reason final] tail]|] eqn:Rest; [|discriminate].
      intro Run. injection Run as -> -> <-. destruct n as [|n].
      * intros Event Line. injection Event as Index <-. apply Nat2Z.inj in Index.
        subst pc. rewrite At in Line. injection Line as <- <- <-.
        exists (Continue dst). now rewrite Nat.add_0_r.
      * rewrite Nat.add_succ_r. exact (IH (S tick) next v tail n Rest).
    + intro Run. injection Run as _ _ <-. destruct n as [|[|n]]; try discriminate.
      intros Event Line. injection Event as Index <-. apply Nat2Z.inj in Index.
      subst pc. rewrite At in Line. injection Line as <- <- <-.
      exists (Stop exit). now rewrite Nat.add_0_r.
Qed.

Theorem loop_event_step fuel rt hs entry code s why t trace n pc out op suffix args :
  run_loop fuel rt hs entry code s = Some (why,t,trace) ->
  nth_error trace n = Some (Z.of_nat pc,out) ->
  nth_error code pc = Some (Ins op suffix args) ->
  exists action, procedure_step rt (hs n pc) (Ins op suffix args)
    (state_after s (firstn n trace)) = Some (action,out).
Proof.
  unfold run_loop. destruct (unique_labels code); [|discriminate].
  destruct (label_pc code entry) as [start|]; [|discriminate].
  exact (run_at_event_step fuel rt hs code 0 start s why t trace n pc out op suffix args).
Qed.

Lemma state_after_event s tr n i u :
  nth_error tr n = Some (i,u) -> state_after s (firstn (S n) tr) = u.
Proof.
  revert s n. induction tr as [|[j v] tr IH]; intros s [|n] Event; try discriminate.
  - now injection Event as _ <-.
  - exact (IH v n Event).
Qed.

(** ## The previous instruction

    An internal run can start anywhere, including at the event
    we want. That exception disappears for a full procedure
    because the runner enters just after a label. *)

Lemma run_at_predecessor fuel rt hs code tick start s why t trace n pc out op suffix args :
  run_at fuel rt hs code tick start s = Some (why,t,trace) ->
  nth_error trace n = Some (Z.of_nat (S pc),out) ->
  nth_error code pc = Some (Ins op suffix args) ->
  (n = 0 /\ start = S pc) \/
  exists k input, n = S k /\ nth_error trace k = Some (Z.of_nat pc,input) /\
    procedure_step rt (hs (tick+k) pc) (Ins op suffix args)
      (state_after s (firstn k trace)) = Some (Continue None,input).
Proof.
  revert tick start s trace n. induction fuel as [|fuel IH]; [intros; discriminate|].
  intros tick start s trace n. cbn [run_at].
  destruct (nth_error code start) as [l|] eqn:At; [|discriminate].
  destruct l as [[|label]|m|f size operands|d]; try discriminate.
  - intros Run Event Line.
    destruct (IH tick (S start) s trace n Run Event Line) as [[_ Eq]|Previous].
    + injection Eq as <-. congruence.
    + now right.
  - destruct (procedure_step rt _ _ _) as [[[dst|exit] v]|] eqn:Step; [| |discriminate].
    + destruct (next_pc _ _ _) as [next|] eqn:Next; [|discriminate].
      destruct (run_at _ _ _ _ _ _ _) as [[[reason final] tail]|] eqn:Rest; [|discriminate].
      intro Run. injection Run as -> -> <-. destruct n as [|n].
      * intro Event. injection Event as Index _. left; split; [reflexivity|exact (Nat2Z.inj start (S pc) Index)].
      * intros Event Line. right.
        destruct (IH (S tick) next v tail n Rest Event Line)
          as [[-> ->]|[k [input [-> [Before Exec]]]]].
        -- destruct dst as [target|].
           ++ exfalso. exact (no_label_inside _ target _ _ _ _ Line Next).
           ++ injection Next as ->. rewrite At in Line. injection Line as <- <- <-.
              exists 0,v. rewrite Nat.add_0_r. now repeat split.
        -- exists (S k), input. split; [reflexivity|]. split; [exact Before|].
           rewrite Nat.add_succ_r. exact Exec.
    + intro Run. injection Run as _ _ <-. destruct n as [|[|n]]; try discriminate.
      intro Event. injection Event as Index _. left; split; [reflexivity|exact (Nat2Z.inj start (S pc) Index)].
Qed.

Theorem loop_predecessor fuel rt hs entry code s why t trace n pc out op suffix args :
  run_loop fuel rt hs entry code s = Some (why,t,trace) ->
  nth_error trace n = Some (Z.of_nat (S pc),out) ->
  nth_error code pc = Some (Ins op suffix args) ->
  exists k input, n = S k /\ nth_error trace k = Some (Z.of_nat pc,input) /\
    procedure_step rt (hs k pc) (Ins op suffix args)
      (state_after s (firstn k trace)) = Some (Continue None,input).
Proof.
  unfold run_loop. destruct (unique_labels code); [|discriminate].
  destruct (label_pc code entry) as [start|] eqn:Entry; [|discriminate].
  intros Run Event Line.
  destruct (run_at_predecessor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Event Line)
    as [[_ ->]|Previous]; [|exact Previous].
  exfalso. exact (no_label_inside _ entry _ _ _ _ Line Entry).
Qed.
