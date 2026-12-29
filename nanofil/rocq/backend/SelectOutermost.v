(** A nested call changes the active [[frame]], but the caller outside
    the file still expects the entry function's return type. When the
    last nested call returns, the active function must be that entry. *)

From Stdlib Require Import List Relations.
From Nanofil Require Import Syntax Semantics Machine Steps Single.
From Backend Require Import Located LocatedAllocation Gimso SelectDriver SelectLiveness.
Import ListNotations.

Fixpoint oldest (f : func) (cs : list (frame * pending)) :=
  match cs with [] => f | (fr,_) :: rest => oldest (fr_fn fr) rest end.

Definition outer c := oldest (fr_fn (c_frame c)) (c_callers c).

Lemma outer_jump ge c b j d : jump_step ge c b j = Next d -> outer d = outer c.
Proof.
  unfold jump_step,edge_step. intro H. cases H; unstuck H; try injection H as H; try (subst d; reflexivity).
  all: destruct (return_step_next _ _ _ H) as (fr & pd & cs & e & m & Stack & ->);
    unfold outer; rewrite Stack; reflexivity.
Qed.

(** A call saves the active function on the stack. A fresh allocation
    changes the environment but leaves that stack alone. *)
Lemma outer_step ge c d : step_rel ge c d -> outer d = outer c.
Proof.
  intro Step. destruct Step as [c d H|c q k base H Fresh]; destruct (fr_at (c_frame c)) as [xs b|b from|b [|i rest] j] eqn:At.
  - destruct (step_snapshot _ _ _ _ _ At H) as [Stack [Fn _]]. unfold outer. now rewrite Stack,Fn.
  - destruct (step_enter _ _ _ _ _ At H) as (blk & e & _ & _ & ->). reflexivity.
  - unfold step in H. rewrite At in H. exact (outer_jump _ _ _ _ _ H).
  - destruct (step_exec_cons _ _ _ _ _ _ _ At H ltac:(discriminate) ltac:(discriminate)) as (_ & out & od & _ & _ & NextStep).
    destruct (inst_next_next _ _ _ _ _ _ _ NextStep) as [(e & ls & m & _ & ->)|(g & args & pd & fr & _ & _ & ->)]; reflexivity.
  - destruct (step_snapshot_fresh _ _ _ _ _ _ At H base) as [Stack [Fn _]]. unfold outer. now rewrite Stack,Fn.
  - exact (False_rect _ (step_enter_fresh _ _ _ _ _ _ At H)).
  - unfold step in H. rewrite At in H. exact (False_rect _ (jump_step_not_fresh _ _ _ _ _ _ H)).
  - destruct (step_exec_cons _ _ _ _ _ _ _ At H ltac:(discriminate) ltac:(discriminate)) as (_ & out & od & _ & _ & NextStep).
    destruct (inst_next_fresh _ _ _ _ _ _ _ _ NextStep) as (cont & _ & Eq).
    rewrite Eq. destruct (cont base) as [[e ls] m]. reflexivity.
Qed.

Lemma outer_run ge lo l next : OpenLocated.open_lreachable LinkedIR.E_boundary ge lo l next ->
  outer (config_of lo next) = outer (config_of lo l).
Proof.
  induction 1; [|reflexivity|congruence].
  destruct H as [l next H|]; [|reflexivity].
  destruct H as [lf cs m fuel s0 d s1 s2 s3 f pm Loss Step Stack During Write After|
    lf cs m fuel s0 d saved pd st f Loss Step Stack Load|lf caller pd cs m fuel d s1 s2 pm Step Stack Loss Write].
  all: pose proof (outer_step _ _ _ Step) as Eq; unfold outer in Eq; rewrite Stack in Eq; exact Eq.
Qed.

Theorem entry_function md ge c l : reached md ge c l -> lc_callers l = [] -> lf_fn (lc_frame l) = call_function c.
Proof.
  intros (fuel & init & first & _ & (fr & st & Frame & Load & -> & ->) & Path) Empty.
  pose proof (outer_run _ _ _ _ Path) as Eq. unfold outer,config_of in Eq. cbn [c_callers c_frame] in Eq.
  rewrite Empty in Eq. exact (eq_trans Eq (proj1 (call_frame_entry (call_function c) (call_arguments c,call_arguments c) fr Frame))).
Qed.
