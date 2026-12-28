(** The selector can fold a [[flight]] into an access that uses
    its pointer. We put both instructions back into a backwards scan.
    The proof keeps the reads of the flight, including the source
    of its [[lower]], separate from the reads of the stored value. *)

From Stdlib Require Import List Bool ZArith Lia Permutation.
From Nanofil Require Import Term Maps Syntax Cfg Semantics Validate.
From Backend Require Import Asm Plan Abi Layout EmitInst Regs Located LocatedGraph LocatedScan LocatedBranch.
Import ListNotations.
Local Open Scope list_scope.

Definition plan_event p := Event (fun n => In n (pinst_uses p)) (pinst_defs p) (pinst_call p).

Lemma non_address_reads a d n : access_place a = AtValue (Tmp d) -> n <> d ->
  In n (access_uses a) -> In n (access_value_uses a).
Proof.
  destruct a; cbn [access_place access_uses access_value_uses]; intros -> Ne;
    rewrite ?in_app_iff; cbn [place_uses value_temps flat_map app In]; intuition congruence.
Qed.

Section Flights.
Context (pm : placement) (tm : nmap nat) (rm : ZMap.t hreg) (bs : list rblock)
  (ins outs : ZMap.t (list nat)).

(** The intermediate demand can be the demand before the whole pair.
    The flight writes no register in the placement, and the access
    still checks its own destination against the live suffix. *)
Lemma expand_pair reads i p j q e : try_fuse_flight reads i p j q = Some e ->
  exists d, pinst_defs p ++ pinst_defs q = d :: einst_defs e /\
    (unplaced pm [d] -> forall before after,
      crosses pm tm rm bs ins outs (selected_event e) before after ->
      crosses pm tm rm bs ins outs (plan_event p) before before /\
      crosses pm tm rm bs ins outs (plan_event q) before after).
Proof.
  unfold try_fuse_flight. intro E.
  repeat match type of E with
  | (if ?x && ?y then _ else _) = _ => destruct (x && y) eqn:Guard
  | (match ?v with _ => _ end) = _ => destruct v
  end; try discriminate. injection E as <-.
  repeat rewrite andb_true_iff in Guard. destruct Guard as [[[Addr Silent] _] _].
  destruct (access_place a) as [[x| |]|] eqn:Place; try discriminate.
  apply term_eqb_eq in Addr. subst x.
  destruct (access_call a) eqn:Call; try discriminate.
  exists d. split; [reflexivity|]. intros Gone before after [Carry Save Pair].
  split; constructor.
  - intros n t N [Read|[Next _]]; [|exact Next]. apply (Carry _ _ N). left.
    apply in_or_app. now left.
  - intros n t N [[Call' _]|[Call' _]]; [discriminate|contradiction Call'; reflexivity].
  - intros n t x u N [_ [hr R]] _ _ D. exfalso. exact (Gone _ _ R D).
  - intros n t N [Read|Next]; apply (Carry _ _ N); [|now right].
    left. apply in_or_app. right. apply (non_address_reads _ _ _ Place); [|exact Read].
    intros ->. destruct N as [_ [hr R]]. apply (Gone _ _ R). now left.
  - intros n t N [[Call' _]|[Call' _]]; cbn [plan_event helper pinst_call] in Call'; congruence.
  - exact Pair.
Qed.

Lemma select_body reads pis idx acc : exists es gone,
  build_einsts_rev reads idx pis acc = rev es ++ acc /\
  Permutation (flat_map pinst_defs pis) (flat_map einst_defs es ++ gone) /\
  (unplaced pm gone -> forall before after,
    scan pm tm rm bs ins outs (map selected_event es) before after ->
    scan pm tm rm bs ins outs (map plan_event pis) before after).
Proof.
  remember (length pis) as fuel.
  assert (Bound : (length pis <= fuel)%nat) by lia. clear Heqfuel.
  revert pis idx acc Bound. induction fuel as [|fuel IH]; intros [|p [|q rest]] idx acc Bound;
    cbn [length] in Bound; try lia.
  1,2: exists [], []; split; [reflexivity|].
  1,2: split; [reflexivity|auto].
  - exists [EPlain idx p], []. split; [reflexivity|]. rewrite app_nil_r. split; [reflexivity|auto].
  - cbn [build_einsts_rev]. destruct (try_fuse_flight _ _ _ _ _) as [e|] eqn:Fuse.
    + destruct (IH rest (idx+2)%Z (e::acc) ltac:(lia)) as (es & gone & Build & Results & Expand).
      destruct (expand_pair _ _ _ _ _ _ Fuse) as (d & D & Pair).
      exists (e::es), (d::gone). split.
      * rewrite Build. cbn [rev]. now rewrite <- app_assoc.
      * split.
        -- cbn [flat_map]. rewrite app_assoc, D. cbn [app]. rewrite <- app_assoc.
           apply Permutation_trans with (d :: einst_defs e ++ flat_map einst_defs es ++ gone).
           ++ apply perm_skip, Permutation_app_head. exact Results.
           ++ rewrite !app_assoc. apply Permutation_middle.
        -- intros Gone before after (mid & Step & Tail).
           destruct (Pair ltac:(intros n r R [E|[]]; apply (Gone _ _ R); now left) _ _ Step) as [A B].
           exists before. split; [exact A|]. exists mid. split; [exact B|].
           apply Expand; [|exact Tail]. intros n r R InGone. apply (Gone _ _ R). now right.
    + destruct (IH (q::rest) (idx+1)%Z (EPlain idx p::acc) ltac:(cbn [length]; lia))
        as (es & gone & Build & Results & Expand).
      exists (EPlain idx p::es), gone. split.
      * cbn [rev]. rewrite <- app_assoc. exact Build.
      * split.
        -- cbn [flat_map]. rewrite <- app_assoc. apply Permutation_app_head. exact Results.
        -- intros Gone before after (mid & Step & Tail). exists mid. split; [exact Step|now apply Expand].
Qed.

(** We combine the lists of discarded results from the two fusions.
    A permutation accounts for every occurrence, even before we use
    the validator's single-definition property. *)
Theorem plan_scan reads pb exit : let eb := build_eblock reads pb in
  ejump_targets (eb_jump eb) = pjump_targets (pb_jump pb) /\ exists gone,
  Permutation (flat_map pinst_defs (pb_insts pb)) (flat_map einst_defs (eb_insts eb) ++ gone) /\
  (unplaced pm gone -> forall before,
    scan pm tm rm bs ins outs (map selected_event (eb_insts eb)) before (at_jump (ejump_uses (eb_jump eb)) exit) ->
    scan pm tm rm bs ins outs (map plan_event (pb_insts pb)) before (at_jump (pjump_uses (pb_jump pb)) exit)).
Proof.
  intro eb. destruct (select_body reads (pb_insts pb) 0 []) as (es & ds & Build & Result & Expand).
  rewrite app_nil_r in Build. pose proof (branch_choice reads pb) as Shape. rewrite Build in Shape.
  destruct (branch_scan pm tm rm bs ins outs exit _ _ _ _ Shape) as (Targets & cs & Defs & Branch).
  rewrite !rev_involutive in Defs, Branch. split; [exact Targets|].
  exists (cs ++ ds). split.
  - rewrite Defs, <- app_assoc in Result. exact Result.
  - intros Gone before Run. apply Expand.
    + intros n r R I. apply (Gone _ _ R). apply in_or_app. now right.
    + apply Branch; [|exact Run]. intros n r R I. apply (Gone _ _ R). apply in_or_app. now left.
Qed.
End Flights.
