(** The validator checks lists of numbered temporaries.
    We relate each list to the operands whose intervals
    cover the point being checked. Distinct operands
    at the same point must have distinct registers if
    both received a register. *)

From Stdlib Require Import List Bool ZArith Lia Sorting.Sorted.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Plan Regs RegsProof LivenessRounds LivenessSweep LivenessCells RegsLiveSets RegsLiveTotal RegsGenKill RegsLiveFixed RegsLivePaths
  RegsColorChoice RegsColorSafe RegsCandidates RegsIntervalPoints RegsIntervalScan.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition domain rm := Some (rm_dom_map rm).

Definition register_set rm xs := nset_of_list (filter_keep_acc (domain rm) xs []).

Definition represents rm actual needed :=
  pts_wf 0 actual /\
  forall t, In t actual -> in_assignment rm t /\ In t needed.

Lemma registers_spec rm xs t :
  In t (register_set rm xs) <-> in_assignment rm t /\ In t xs.
Proof.
  unfold register_set, domain. rewrite (proj2 (nset_of_list_spec _)), filter_selected,
    in_assignment_spec. reflexivity.
Qed.

Lemma registers_represent rm xs : represents rm (register_set rm xs) xs.
Proof.
  split; [apply nset_of_list_spec|]. intros t H. now apply registers_spec.
Qed.

Lemma represents_union rm a b xs ys :
  represents rm a xs -> represents rm b ys ->
  represents rm (nset_union a b) (xs ++ ys).
Proof.
  intros [A First] [B Second]. destruct (nset_union_spec _ _ A B) as [Sorted Members].
  split; [exact Sorted|]. intro t. rewrite Members, in_app_iff.
  intros [Left|Right]; [destruct (First t Left)|destruct (Second t Right)]; auto.
Qed.

Lemma represents_mid rm a xs ds :
  represents rm a xs ->
  represents rm (nset_sub a (register_set rm ds)) (live_without_list ds xs).
Proof.
  intros [A After].
  destruct (nset_sub_spec _ _ A (proj1 (registers_represent rm ds))) as [Sorted Members].
  split; [exact Sorted|]. intro t. rewrite Members, live_without_list_in, registers_spec.
  intros [Later Skip]. destruct (After _ Later). tauto.
Qed.

Lemma represents_incl rm a xs ys :
  represents rm a xs -> incl xs ys -> represents rm a ys.
Proof.
  intros [A Has] Sub. split; [exact A|].
  intros t Member. destruct (Has t Member) as [Mapped Here]. split; [exact Mapped|now apply Sub].
Qed.

(** ## Checking one set

    The accumulator records the registers seen so far.
    Pairwise disjointness and the strict order of the
    temporary numbers ensure that the next register
    has not yet appeared. *)

Definition apart (rm : assignment) ts :=
  forall t u r, In t ts -> In u ts ->
    zmap_find_nat t rm = Some r -> zmap_find_nat u rm = Some r -> t = u.

Lemma no_collision rm ts :
  pts_wf 0 ts -> apart rm ts -> no_dup_hregs rm ts = true.
Proof.
  assert (Check : forall xs seen, pts_wf 0 xs -> apart rm xs ->
    (forall t r, In t xs -> zmap_find_nat t rm = Some r -> ~ In r seen) ->
    no_dup_hregs_acc rm xs seen = true).
  { induction xs as [|t xs IH]; intros seen Sorted Separate Prior; [reflexivity|].
    destruct Sorted as [_ Tail].
    pose proof (pts_wf_weaken _ _ _ (Nat.le_0_l _) Tail) as Rest.
    assert (Other : apart rm xs).
    { intros u v h First Second. exact (Separate u v h (or_intror First) (or_intror Second)). }
    cbn [no_dup_hregs_acc]. destruct (zmap_find_nat t rm) as [r|] eqn:Here.
    - destruct (hreg_in_list r seen) eqn:Used.
      + apply hreg_in_list_spec in Used. now destruct (Prior _ _ (or_introl eq_refl) Here Used).
      + apply IH; [exact Rest|exact Other|].
        intros u h Member At [<-|Old].
        * pose proof (Separate t u r (or_introl eq_refl) (or_intror Member) Here At).
          pose proof (in_pts_ge_bound _ _ _ Tail Member). lia.
        * exact (Prior u h (or_intror Member) At Old).
    - apply IH; [exact Rest|exact Other|].
      intros u h Member. exact (Prior u h (or_intror Member)). }
  intros Sorted Separate. exact (Check ts [] Sorted Separate (fun _ _ _ _ H => H)).
Qed.

Lemma callee_check rm ts :
  (forall t r, In t ts -> zmap_find_nat t rm = Some r -> hreg_callee_saved r = true) ->
  all_callee_saved rm ts = true.
Proof.
  induction ts as [|t ts IH]; intro All; [reflexivity|].
  assert (Rest : all_callee_saved rm ts = true).
  { apply IH. intros u r Here. apply All. now right. }
  cbn [all_callee_saved]. destruct (zmap_find_nat t rm) as [r|] eqn:At; [|exact Rest].
  now rewrite (All _ _ (or_introl eq_refl) At).
Qed.

Record respects keep m (calls : list nat) (rm : assignment) : Prop := {
  considered : forall t, in_assignment rm t -> kept keep t;
  separated : forall t u r p, zmap_find_nat t rm = Some r -> zmap_find_nat u rm = Some r ->
    covers m t p -> covers m u p -> t = u;
  saved : forall t r p, zmap_find_nat t rm = Some r ->
    covers m t p -> In p calls -> hreg_callee_saved r = true
}.

Lemma marked_apart keep m calls rm p a xs :
  respects keep m calls rm -> marked keep m p xs ->
  represents rm a xs -> no_dup_hregs rm a = true.
Proof.
  intros [Tracked Separate _] At [Sorted Has]. apply no_collision; [exact Sorted|].
  intros t u r First Second A B.
  destruct (Has _ First) as [Left Here]. destruct (Has _ Second) as [Right There].
  exact (Separate _ _ _ _ A B (At _ (Tracked _ Left) Here) (At _ (Tracked _ Right) There)).
Qed.

Lemma marked_saved keep m calls rm p a xs :
  respects keep m calls rm -> marked keep m p xs -> In p calls ->
  represents rm a xs -> all_callee_saved rm a = true.
Proof.
  intros [Tracked _ Save] At Call [_ Has]. apply callee_check.
  intros t r Member Assigned. destruct (Has _ Member) as [Keep Here].
  exact (Save _ _ _ Assigned (At _ (Tracked _ Keep) Here) Call).
Qed.
