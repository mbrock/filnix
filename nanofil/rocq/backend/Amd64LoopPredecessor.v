(** A jump can enter a loop more than once, but it can only land
    just after a label. If the preceding line is an instruction,
    reaching the next line means the machine just executed that
    instruction and fell through.

    We locate that execution in the trace and recover its input
    state. Each visit uses its own choices of undefined flags,
    even when two visits have the same program counter. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Backend Require Import Asm Layout Amd64Labels Amd64Machine Amd64Flow Amd64Procedure
  Amd64ProcedureFlow Amd64ProcedureLoop Amd64LoopTrace.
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

Lemma observed_step rt hs code tick start s trace n pc out op suffix args :
  observes rt hs code tick start s trace ->
  nth_error trace n = Some (Z.of_nat pc,out) ->
  nth_error code pc = Some (Ins op suffix args) ->
  exists action, procedure_step rt (hs (tick+n) pc) (Ins op suffix args)
    (state_after s (firstn n trace)) = Some (action,out).
Proof.
  intro Run. revert n.
  induction Run as [|tick start s name tr At Path IH
    |tick start s f size operands action v At Step
    |tick start s f size operands dst v next tail At Step Next Path IH];
    intros n Event Line.
  - destruct n; discriminate.
  - exact (IH n Event Line).
  - destruct n as [|[|n]]; try discriminate.
    injection Event as Index <-. apply Nat2Z.inj in Index.
    subst pc. rewrite At in Line. injection Line as <- <- <-.
    exists action. now rewrite Nat.add_0_r.
  - destruct n as [|n].
    + injection Event as Index <-. apply Nat2Z.inj in Index.
      subst pc. rewrite At in Line. injection Line as <- <- <-.
      exists (Continue dst). now rewrite Nat.add_0_r.
    + rewrite Nat.add_succ_r. exact (IH n Event Line).
Qed.

Theorem loop_event_step rt hs entry code s trace n pc out op suffix args :
  loop_trace rt hs entry code s trace ->
  nth_error trace n = Some (Z.of_nat pc,out) ->
  nth_error code pc = Some (Ins op suffix args) ->
  exists action, procedure_step rt (hs n pc) (Ins op suffix args)
    (state_after s (firstn n trace)) = Some (action,out).
Proof.
  intros (start & Entry & Path).
  exact (observed_step rt hs code 0 start s trace n pc out op suffix args Path).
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
    we want. That exception disappears for a trace of a procedure
    because the runner enters just after a label. *)

Lemma observed_predecessor rt hs code tick start s trace n pc out op suffix args :
  observes rt hs code tick start s trace ->
  nth_error trace n = Some (Z.of_nat (S pc),out) ->
  nth_error code pc = Some (Ins op suffix args) ->
  (n = 0 /\ start = S pc) \/
  exists k input, n = S k /\ nth_error trace k = Some (Z.of_nat pc,input) /\
    procedure_step rt (hs (tick+k) pc) (Ins op suffix args)
      (state_after s (firstn k trace)) = Some (Continue None,input).
Proof.
  intro Run. revert n.
  induction Run as [|tick start s name tr At Path IH
    |tick start s f size operands action v At Step
    |tick start s f size operands dst v next tail At Step Next Path IH];
    intros n Event Line.
  - destruct n; discriminate.
  - destruct (IH n Event Line) as [[_ Eq]|Previous].
    + injection Eq as <-. congruence.
    + now right.
  - destruct n as [|[|n]]; try discriminate.
    injection Event as Index _. left. split; [reflexivity|exact (Nat2Z.inj start (S pc) Index)].
  - destruct n as [|n].
    + injection Event as Index _. left. split; [reflexivity|exact (Nat2Z.inj start (S pc) Index)].
    + right. destruct (IH n Event Line) as [[-> ->]|[k [input [-> [Before Exec]]]]].
      * destruct dst as [target|].
        -- exfalso. exact (no_label_inside _ target _ _ _ _ Line Next).
        -- injection Next as ->. rewrite At in Line. injection Line as <- <- <-.
           exists 0,v. rewrite Nat.add_0_r. now repeat split.
      * exists (S k), input. split; [reflexivity|]. split; [exact Before|].
        rewrite Nat.add_succ_r. exact Exec.
Qed.

Theorem loop_predecessor rt hs entry code s trace n pc out op suffix args :
  loop_trace rt hs entry code s trace ->
  nth_error trace n = Some (Z.of_nat (S pc),out) ->
  nth_error code pc = Some (Ins op suffix args) ->
  exists k input, n = S k /\ nth_error trace k = Some (Z.of_nat pc,input) /\
    procedure_step rt (hs k pc) (Ins op suffix args)
      (state_after s (firstn k trace)) = Some (Continue None,input).
Proof.
  intros (start & Entry & Path) Event Line.
  destruct (observed_predecessor _ _ _ _ _ _ _ _ _ _ _ _ _ Path Event Line)
    as [[_ ->]|Previous]; [|exact Previous].
  exfalso. exact (no_label_inside _ entry _ _ _ _ Line Entry).
Qed.
