(** Two descriptions of a parallel move can disagree about whether
    the source already holds a word. The scheduler consults that bit
    only to discard a move back to the same location. We prove that
    the remaining moves yield identical lines, even through cycles. *)
From Stdlib Require Import List Bool.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Regs RegsProof.
Import ListNotations.

(** Breaking a cycle replaces reads with reads of the scratch location.
    We retain the bit for that destination as well, so the result holds
    even for lists that write the scratch location. *)
Definition normal m :=
  let d := pmv_dst m in let s := pmv_src m in
  let keep := match d,s with
    | PmCycleTmp,_ => true | _,PsLoc l => pm_loc_eqb d l | _,_ => false end in
  mkPMove (pmv_half m) (keep && pmv_src_w m) d s.

Lemma reads l ms : loc_read_in_pmoves l (map normal ms) = loc_read_in_pmoves l ms.
Proof.
  induction ms as [|m ms IH]; [reflexivity|]. cbn [map loc_read_in_pmoves]. now rewrite IH.
Qed.

Lemma pick ms acc : pick_ready_pmove (map normal ms) (map normal acc) =
  option_map (fun step => (normal (fst step),map normal (snd step))) (pick_ready_pmove ms acc).
Proof.
  revert acc. induction ms as [|m ms IH]; intros acc; [reflexivity|].
  cbn [map pick_ready_pmove normal pmv_dst]. rewrite !reads.
  destruct (_ && _); [|exact (IH (m::acc))].
  cbn [option_map fst snd]. now rewrite !rev_append_rev,map_app,map_rev.
Qed.

Lemma substitute old ms : map normal (subst_pmove_src old (map normal ms) []) =
  map normal (subst_pmove_src old ms []).
Proof.
  rewrite !subst_pmove_src_eq. cbn [rev app]. induction ms as [|[h w d s] ms IH]; [reflexivity|].
  cbn [map filter].
  assert (Same : forall m, pmove_is_nop (normal m) = pmove_is_nop m).
  { intros [a b dst src]. destruct dst,src; cbn [normal pmove_is_nop pmv_dst pmv_src pmv_half pmv_src_w];
      try reflexivity; destruct (pm_loc_eqb _ _); reflexivity. }
  assert (Step : normal (subst_pmove_one old (normal (mkPMove h w d s))) =
    normal (subst_pmove_one old (mkPMove h w d s))).
  { destruct d,s; unfold subst_pmove_one,normal; cbn [pmv_src pmv_dst pmv_half pmv_src_w]; try reflexivity;
      destruct (pm_loc_eqb l old); cbn [pm_loc_eqb]; now rewrite ?andb_assoc,?andb_diag. }
  rewrite <- (Same (subst_pmove_one old (normal (mkPMove h w d s)))),Step,Same.
  destruct (negb _); cbn [map]; now rewrite ?Step,IH.
Qed.

Lemma schedule fuel ms acc : compile_pmoves_fuel fuel (map normal ms) acc = compile_pmoves_fuel fuel ms acc.
Proof.
  revert ms acc. induction fuel as [|fuel IH]; intros [|m ms] acc; try reflexivity.
  pose proof (pick (m::ms) []) as Pick. cbn [map compile_pmoves_fuel] in Pick |- *.
  rewrite Pick. destruct (pick_ready_pmove (m::ms) []) as [[step rest]|]; cbn [option_map fst snd].
  - apply IH.
  - pose proof (substitute (pmv_dst m) (m::ms)) as Sub. cbn [map] in Sub.
    cbn [normal pmv_dst]. rewrite <- (IH (subst_pmove_src (pmv_dst m) (normal m::map normal ms) [])),Sub. apply IH.
Qed.

Definition clean ms := map normal (filter (fun m => negb (pmove_is_nop m)) ms).

Theorem agreement ms ns : clean ms = clean ns -> compile_pmoves ms = compile_pmoves ns.
Proof.
  assert (Run : forall xs, compile_pmoves xs = compile_pmoves_fuel (S (2 * length (clean xs))) (clean xs) []).
  { intros xs. unfold compile_pmoves,clean. rewrite drop_nop_pmoves_acc_eq,length_map,schedule. reflexivity. }
  intros Same. now rewrite (Run ms),(Run ns),Same.
Qed.
