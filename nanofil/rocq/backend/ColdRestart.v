(** The linked cursor can forget the atomic map guarantee between
    cuts. At a cut it must restart with the original framed history.
    The leaf carries that history even when the segment has forgotten it. *)
From Stdlib Require Import List Relations.
From Nanofil Require Import Semantics.
From Backend Require Import Amd64Machine Amd64File SelectTerms Located Gimso SelectRep SelectRouting.
From Backend Require BufferEntry.
From Backend Require SelectRun ColdLinked LinkedIR.

Section Restart.
Context {rt code} {a : addresses rt code} (mode : routing a) (extra : list Values.ptr) (L : LinkedIR.links)
  (result : FileCall.exit_contract) (ge : genv) (lo : layout) (cut : nat -> bool)
  (rep : function_call -> lconfig -> nat -> machine -> Prop) (c : function_call).
Let run E := run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo cut rep c.
Let strong := run (ColdLinked.framed extra L).
Let weak := run (LinkedIR.E_link_roots extra L).

Lemma forget stop l p u : strong stop l p u -> weak stop l p u.
Proof.
  intro Tree. apply as_tree in Tree. apply as_tree.
  exact (SelectRun.carry_path a _ _ _ _ result result ge lo c cut rep rep l stop l p u
    (ColdLinked.linked extra L ge) (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) Tree (rt_refl _ _ _)).
Qed.

Lemma again : (forall l p u, reaches mode c p u -> strong (cut p) l p u -> strong false l p u) ->
  forall l p u, reaches mode c p u -> weak (cut p) l p u -> weak false l p u.
Proof.
  intros Restart l p u Prefix Tree. destruct (cut p) eqn:At; [|exact Tree].
  apply as_tree in Tree. inversion Tree; subst. apply forget. apply Restart; [exact Prefix|].
  rewrite At. apply as_tree. now apply SelectRun.leaf.
Qed.
End Restart.
From Backend Require Import OpenLocated.
Lemma project extra L md ge c l :
  open_reached (ColdLinked.framed extra L) md ge c l -> open_reached (LinkedIR.E_link_roots extra L) md ge c l.
Proof.
  intros (fuel & initial & first0 & Neg & Start & Steps). exists fuel,initial,first0.
  split; [exact Neg|]. split; [exact Start|]. clear Start. induction Steps.
  - apply rt_step. destruct H; [now apply located_core|].
    eapply located_import; [eassumption|eassumption|eassumption|apply ColdLinked.linked; eassumption|eassumption..].
  - apply rt_refl.
  - eapply rt_trans; eassumption.
Qed.
