(** The allocator can process the candidates in any
    order. It may leave some of them in stack slots.
    We prove that two different temporaries assigned
    the same register never share an interval point
    and that every call leaves the required registers
    intact. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Plan Regs RegsProof RegsColorChoice.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition ranges := ZMap.t (list ival).
Definition poll_map := ZMap.t bool.
Definition assignment := ZMap.t hreg.

Definition intervals_ok (ivm : ranges) :=
  forall t ivs, zmap_find_nat t ivm = Some ivs -> ivals_wf 0 ivs.

Definition occupies (ivm : ranges) t p :=
  exists ivs, zmap_find_nat t ivm = Some ivs /\ in_ivals p ivs.

Definition at_poll (polls : poll_map) t := zmap_find_nat t polls = Some true.

Definition must_save (polls : poll_map) t ivs calls :=
  (match zmap_find_nat t polls with Some b => b | None => false end) ||
  ivals_hit_points ivs calls.

Record coloring ivm calls polls (rm : assignment) : Prop := {
  exclusive : forall t u r p,
    zmap_find_nat t rm = Some r -> zmap_find_nat u rm = Some r ->
    occupies ivm t p -> occupies ivm u p -> t = u;
  saved_at_call : forall t r p, zmap_find_nat t rm = Some r ->
    occupies ivm t p -> In p calls -> hreg_callee_saved r = true;
  saved_at_poll : forall t r, zmap_find_nat t rm = Some r ->
    at_poll polls t -> hreg_callee_saved r = true
}.

Record occupied_slots ivm calls polls st rm : Prop := {
  all_slots : forall r, In r (map fst st);
  valid_slots : forall r, ivals_wf 0 (lookup_reg_ivals r st);
  recorded : forall t r p, zmap_find_nat t rm = Some r ->
    occupies ivm t p -> in_ivals p (lookup_reg_ivals r st);
  consistent : coloring ivm calls polls rm
}.

Lemma first_slots ivm calls polls :
  occupied_slots ivm calls polls init_reg_slots (ZMap.empty hreg).
Proof.
  constructor.
  - intros []; cbn [init_reg_slots all_hregs map fst In]; tauto.
  - intros []; exact I.
  - intros t r p At. unfold zmap_find_nat in At. rewrite ZF.empty_o in At. discriminate.
  - constructor; unfold zmap_find_nat; intros; discriminate.
Qed.

Lemma find_assigned (rm : assignment) i r t h :
  zmap_find_nat t (zmap_add_nat i r rm) = Some h ->
  (t = i /\ h = r) \/ (t <> i /\ zmap_find_nat t rm = Some h).
Proof.
  unfold zmap_find_nat, zmap_add_nat. destruct (Nat.eq_dec t i) as [->|Other].
  - rewrite ZF.add_eq_o by reflexivity. intro H. injection H as ->. now left.
  - rewrite ZF.add_neq_o by lia. now right.
Qed.

(** ## Choosing a register

    If a new interval and an earlier one contain the
    same point, the earlier interval already occupies
    the slot. The disjointness test rules out choosing
    that register for the new value. *)

Section Painting.
Context {ivm : ranges} {calls : list nat} {polls : poll_map}.
Context {st : reg_slots_state} {rm : assignment}.
Context {i : nat} {ivs : list ival} {h : hreg}.
Hypothesis Intervals : intervals_ok ivm.
Hypothesis Times : pts_wf 0 calls.
Hypothesis Slots : occupied_slots ivm calls polls st rm.
Hypothesis Marks : zmap_find_nat i ivm = Some ivs.
Hypothesis Save : suitable (must_save polls i ivs calls) h.
Hypothesis Free : ivals_disjoint ivs (lookup_reg_ivals h st) = true.

Lemma conflict t p :
  zmap_find_nat t rm = Some h -> occupies ivm t p -> occupies ivm i p -> False.
Proof.
  intros Old Other (xs & Here & At). rewrite Marks in Here. injection Here as <-.
  exact (ivals_disjoint_sound _ _ _ (Intervals _ _ Marks) (valid_slots _ _ _ _ _ Slots h)
    Free At (recorded _ _ _ _ _ Slots t h p Old Other)).
Qed.

Lemma paint_safe : coloring ivm calls polls (zmap_add_nat i h rm).
Proof.
  destruct (consistent _ _ _ _ _ Slots) as [Apart Call Poll].
  constructor.
  - intros t u r p First Second Left Right.
    apply find_assigned in First as [[-> ->]|[_ First]];
      apply find_assigned in Second as [[-> E]|[_ Second]].
    + reflexivity.
    + exfalso. exact (conflict _ _ Second Right Left).
    + subst r. exfalso. exact (conflict _ _ First Left Right).
    + exact (Apart _ _ _ _ First Second Left Right).
  - intros t r p At Has Point.
    apply find_assigned in At as [[-> ->]|[_ Old]]; [|exact (Call _ _ _ Old Has Point)].
    destruct Has as (xs & Found & InPoint). rewrite Marks in Found. injection Found as <-.
    apply Save. unfold must_save. apply orb_true_iff. right.
    destruct (ivals_hit_points ivs calls) eqn:Test; [reflexivity|].
    now destruct (ivals_hit_points_sound _ _ _ (Intervals _ _ Marks) Times Test InPoint Point).
  - intros t r At Mark.
    apply find_assigned in At as [[-> ->]|[_ Old]]; [|exact (Poll _ _ Old Mark)].
    apply Save. unfold must_save. unfold at_poll in Mark. now rewrite Mark.
Qed.

Lemma paint_slots :
  occupied_slots ivm calls polls (update_reg_ivals h (ivals_union (lookup_reg_ivals h st) ivs) st)
    (zmap_add_nat i h rm).
Proof.
  pose proof (all_slots _ _ _ _ _ Slots) as Present.
  pose proof (valid_slots _ _ _ _ _ Slots) as Sorted.
  destruct (ivals_union_sound _ _ (Sorted h) (Intervals _ _ Marks)) as [Good Member].
  constructor.
  - intro r. rewrite same_slots. apply Present.
  - intro r. destruct (hreg_eqb r h) eqn:Eq.
    + apply hreg_eqb_spec in Eq. subst. rewrite chosen_slot by apply Present. exact Good.
    + rewrite untouched_slot; [apply Sorted|]. intro Same. subst. now rewrite hreg_eqb_refl in Eq.
  - intros t r p At Has. apply find_assigned in At as [[-> ->]|[_ Old]].
    + rewrite chosen_slot by apply Present. apply Member. right.
      destruct Has as (xs & Found & InPoint). rewrite Marks in Found. now injection Found as <-.
    + pose proof (recorded _ _ _ _ _ Slots _ _ _ Old Has) as Placed.
      destruct (hreg_eqb r h) eqn:Eq.
      * apply hreg_eqb_spec in Eq. subst. rewrite chosen_slot by apply Present. apply Member.
        now left.
      * rewrite untouched_slot; [exact Placed|]. intro Same. subst. now rewrite hreg_eqb_refl in Eq.
  - exact paint_safe.
Qed.

End Painting.


(** ## All candidates

    The order affects the result of coloring. It does
    not affect these invariants. We also trace each
    key in the final assignment to the candidate list. *)

Definition chosen_registers candidates ivm calls polls partners :=
  color_candidates candidates ivm calls polls partners init_reg_slots (ZMap.empty hreg).

Theorem coloring_safe candidates ivm calls polls partners :
  intervals_ok ivm -> pts_wf 0 calls ->
  coloring ivm calls polls (chosen_registers candidates ivm calls polls partners).
Proof.
  intros Intervals Times. unfold chosen_registers.
  generalize (first_slots ivm calls polls).
  generalize init_reg_slots, (ZMap.empty hreg).
  induction candidates as [|i rest IH]; intros st rm Slots.
  - exact (consistent _ _ _ _ _ Slots).
  - cbn [color_candidates].
    destruct (zmap_find_nat i ivm) as [[|iv more]|] eqn:Marks; try now apply IH.
    fold (must_save polls i (iv :: more) calls).
    fold (preferences partners rm i (must_save polls i (iv :: more) calls)).
    destruct (pick_free_hreg _ _ _) as [h|] eqn:Pick; [|now apply IH].
    destruct (choice_safe _ _ _ _ _ _ _ Pick) as [Save Free].
    apply IH. exact (paint_slots Intervals Times Slots Marks Save Free).
Qed.

Theorem colored_candidate candidates ivm calls polls partners z h :
  ZMap.find z (chosen_registers candidates ivm calls polls partners) = Some h ->
  exists t, z = Z.of_nat t /\ In t candidates.
Proof.
  assert (Extend : forall xs st rm,
    ZMap.find z (color_candidates xs ivm calls polls partners st rm) = Some h ->
    ZMap.find z rm = Some h \/ exists t, z = Z.of_nat t /\ In t xs).
  { induction xs as [|i xs IH]; intros st rm.
    - cbn [color_candidates]. now left.
    - assert (Later : forall st', ZMap.find z (color_candidates xs ivm calls polls partners st' rm) = Some h ->
        ZMap.find z rm = Some h \/ exists t, z = Z.of_nat t /\ In t (i :: xs)).
      { intros st' Got. destruct (IH _ _ Got) as [Old|(t & Eq & Member)]; [now left|].
        right. exists t. split; [exact Eq|now right]. }
      cbn [color_candidates].
      destruct (zmap_find_nat i ivm) as [[|iv more]|]; try apply Later.
      destruct (pick_free_hreg _ _ _) as [r|]; [|apply Later].
      intro Got. destruct (IH _ _ Got) as [Old|(t & Eq & Member)].
      + destruct (Z.eq_dec z (Z.of_nat i)) as [Eq|Other].
        * right. exists i. split; [exact Eq|now left].
        * left. unfold zmap_add_nat in Old. now rewrite ZF.add_neq_o in Old by congruence.
      + right. exists t. split; [exact Eq|now right]. }
  intro Got. destruct (Extend _ _ _ Got) as [Empty|Found]; [|exact Found].
  rewrite ZF.empty_o in Empty. discriminate.
Qed.
