(** Neither file calls a function defined in its own module. An import
    can add a frame to the image history, but it cannot leave a caller
    on the located stack of either file. *)
From Stdlib Require Import List Bool ZArith Relations.
From Nanofil Require Import Term Maps Syntax Semantics Machine Steps Single Walk ExternalMachine.
From Backend Require Import Located LocatedAllocation Gimso OpenLocated SelectDriver SelectWindows.
From Backend Require OpenIR LocatedSharedCaps SelectScope.
Import ListNotations.

Section Outer.
Context (ge : genv).
Let md := ge_module ge.
Let no_call := SelectScope.stays md (fun _ => false).
Hypothesis Imports : forall f, In (IFunc f) md -> SelectScope.outgoing md (fun _ => false) f.

Definition alone c := c_callers c = [] /\ In (IFunc (fr_fn (c_frame c))) md /\
  match fr_at (c_frame c) with Exec _ xs _ => forallb no_call xs = true | _ => True end.

Lemma core c next : step_rel ge c next -> alone c -> alone next.
Proof.
  unfold alone. intros Step [Empty [Member Rest]].
  destruct (fr_at (c_frame c)) as [xs l|l from|l [|i tail] j] eqn:At.
  - destruct Step as [c next H|c q k base H Fresh].
    1: destruct (step_snapshot _ _ _ _ _ At H) as (Cs & Fn & _ & _ & Pt).
    2: destruct (step_snapshot_fresh _ _ _ _ _ _ At H base) as (Cs & Fn & _ & _ & Pt).
    all: rewrite Cs,Pt,Fn; auto.
  - destruct Step as [c next H|c q k base H Fresh].
    + destruct (step_enter _ _ _ _ _ At H) as (b & e & Found & _ & ->).
      split; [exact Empty|]. split; [exact Member|]. apply forallb_forall.
      intros i I0. exact (Imports _ Member b i (proj1 (find_block_in _ _ _ Found)) I0).
    + exact (False_rect _ (step_enter_fresh _ _ _ _ _ _ At H)).
  - destruct Step as [c next H|c q k base H Fresh]; unfold Semantics.step in H; rewrite At in H.
    + destruct (InterpSingle.I.jump_step_next _ _ _ _ _ H) as [(t & _ & ->)|(_ & o & Ret)].
      * exact (conj Empty (conj Member I)).
      * destruct (return_step_next _ _ _ Ret) as (fr & pd & cs & e & m & Cs & ->). congruence.
    + exact (False_rect _ (jump_step_not_fresh _ _ _ _ _ _ H)).
  - apply andb_true_iff in Rest as [Head Tail].
    destruct Step as [c next H|c q k base H Fresh];
      destruct (step_exec_cons _ _ _ _ _ _ _ At H ltac:(discriminate) ltac:(discriminate))
        as (_ & out & od & X & Doom & Next).
    + destruct (inst_next_next _ _ _ _ _ _ _ Next) as [(e & ls & m & _ & ->)|(g & ys & pd & callee & Eq & Frame & ->)].
      * exact (conj Empty (conj Member Tail)).
      * destruct (LocatedSharedCaps.continued _ _ _ _ _ _ Doom) as [<-|[(o & Bad)|(? & ? & ? & ? & ? & _ & Bad)]]; try congruence.
        rewrite Eq in X. discriminate (proj2 (SelectScope.destination ge (fun _ => false) _ _ _ _ _ _ Head X)).
    + destruct (inst_next_fresh _ _ _ _ _ _ _ _ Next) as (h & _ & Eq).
      rewrite Eq. destruct (h base) as [[e ls] m]. exact (conj Empty (conj Member Tail)).
Qed.

Lemma advance E lo l next : open_lstep E ge lo l next -> alone (config_of lo l) -> alone (config_of lo next).
Proof.
  intros Move Before. destruct Move as [l next Step|l site xs o m' e s0 s1 s2 lf pm c _ Site Args Effect Result During Writes].
  - destruct Step as [lf cs m fuel s0 d s1 s2 s3 f pm Loss Move Cs During Write After
      |lf cs m fuel s0 d suspended pd st f Loss Move Cs Load
      |lf caller pd cs m fuel d s1 s2 pm Move Cs Loss Write];
      destruct (core _ _ Move Before) as [Empty Rest]; rewrite Cs in Empty.
    + exact (conj Empty Rest).
    + discriminate.
    + discriminate (proj1 Before).
  - destruct Before as [Empty [Member Tail]].
    destruct (OpenIR.site_instruction _ _ _ Site) as [_ [i [At _]]].
    change (fr_at (c_frame (config_of lo l)) = Exec (site_label site) (i :: site_rest site) (site_jump site)) in At.
    rewrite At in Tail. apply andb_true_iff in Tail as [_ Remaining]. exact (conj Empty (conj Member Remaining)).
Qed.

Lemma outer E c l : In (IFunc (call_function c)) md -> open_reached E md ge c l -> lc_callers l = [].
Proof.
  intros Member (fuel & init & first & _ & (fr & st & Frame & _ & _ & ->) & Path).
  assert (Start : alone (config_of (layout_of md) (mkLConfig (placed fr st) [] (call_memory c) fuel))).
  { unfold call_frame in Frame. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
    injection Frame as <-. split; [reflexivity|]. split; [exact Member|]. cbn [config_of c_frame placed frame_of fr_at lf_at].
    destruct (variadic_func _); exact I. }
  assert (End : alone (config_of (layout_of md) l)) by (revert Start; induction Path; eauto using advance).
  destruct End as [Empty _]. destruct (lc_callers l) eqn:Cs; [reflexivity|]. cbn [config_of c_callers] in Empty.
  rewrite Cs in Empty. discriminate.
Qed.
End Outer.
