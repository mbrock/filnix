(** The interval builder walks instructions forward
    and the validator walks them backward. We meet
    in the middle. If a temporary is live at a point,
    an earlier and a later mark enclose that point.
    This argument allows the last read and a new
    definition to share a register. *)

From Stdlib Require Import List Bool ZArith Lia Sorting.Sorted.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Plan Regs RegsProof LivenessRounds LivenessSweep LivenessCells RegsLiveSets RegsLiveTotal RegsGenKill RegsLiveFixed RegsLivePaths
  RegsColorChoice RegsColorSafe RegsCandidates RegsIntervalPoints RegsIntervalScan RegsColorCheck.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition past keep m p xs :=
  forall t, kept keep t -> In t xs -> exists i, covers m t i /\ i <= p.

Definition future keep m p xs :=
  forall t, kept keep t -> In t xs -> exists i, covers m t i /\ p <= i.

Definition before ri after :=
  ri_uses ri ++ live_without_list (ri_defs ri) after.

Lemma used_later keep m calls p ris tail :
  scan_marks keep m calls p ris ->
  future keep m (jump_point p ris) tail ->
  future keep m p (insts_need ris tail).
Proof.
  revert p. induction ris as [|ri ris IH]; intros p Scan Last; [exact Last|].
  destruct Scan as [Step Rest].
  intros t Keep Need. cbn [insts_need] in Need.
  rewrite in_app_iff, live_without_list_in in Need.
  destruct Need as [Use|[Later _]].
  - exists p. split; [exact (read_at _ _ _ _ _ Step _ Keep Use)|lia].
  - destruct (IH _ Rest Last t Keep Later) as (j & Hit & Le).
    exists j. split; [exact Hit|]. unfold next in Le. lia.
Qed.

Lemma defined_earlier keep m calls p ri after :
  instruction_marks keep m calls p ri ->
  past keep m p (before ri after) -> past keep m (S (S (S p))) after.
Proof.
  intros Step First t Keep Used.
  destruct (in_dec Nat.eq_dec t (ri_defs ri)) as [Here|Other].
  - exists (S (S (S p))). split; [exact (written_at _ _ _ _ _ Step _ Keep Here)|lia].
  - assert (Prior : In t (before ri after)).
    { unfold before. apply in_or_app. right. now apply live_without_list_in. }
    destruct (First _ Keep Prior) as (j & Hit & Le). exists j. split; [exact Hit|lia].
Qed.

Lemma covers_lifetime keep m p left right xs :
  left <= p <= right ->
  past keep m left xs -> future keep m right xs ->
  marked keep m p xs.
Proof.
  intros Bounds First Last t Keep Member.
  destruct (First _ Keep Member) as (i & Start & Early).
  destruct (Last _ Keep Member) as (j & End & Late).
  exact (bracket _ _ _ _ p Start End ltac:(lia)).
Qed.

(** ## The points checked at one instruction

    A definition must be separate from every value
    live after the instruction. A call while operands
    are being read must save those operands too. *)

Lemma definitions_marked keep m calls p ri after :
  instruction_marks keep m calls p ri ->
  past keep m p (before ri after) -> future keep m (next p) after ->
  marked keep m (S (S (S p))) (after ++ ri_defs ri).
Proof.
  intros Step Early Late.
  pose proof (defined_earlier _ _ _ _ _ _ Step Early) as Past.
  intros t Keep Member. apply in_app_iff in Member as [Later|Def].
  - exact (covers_lifetime keep m (S (S (S p))) (S (S (S p))) (next p) after ltac:(unfold next; lia) Past Late t Keep Later).
  - exact (written_at _ _ _ _ _ Step t Keep Def).
Qed.

Lemma across_marked keep m p ri after point :
  p <= point <= next p ->
  past keep m p (before ri after) -> future keep m (next p) after ->
  marked keep m point (live_without_list (ri_defs ri) after).
Proof.
  intros Bounds Early Late.
  apply (covers_lifetime keep m point p (next p) _ Bounds).
  - intros t Keep Present. apply Early; [exact Keep|]. unfold before.
    apply in_or_app. now right.
  - intros t Keep Present. apply Late; [exact Keep|]. now apply live_without_list_in in Present.
Qed.

Lemma inputs_marked keep m calls p ri after :
  instruction_marks keep m calls p ri ->
  past keep m p (before ri after) -> future keep m (next p) after ->
  marked keep m p (before ri after).
Proof.
  intros Step Early Late t Keep Member. unfold before in Member.
  apply in_app_iff in Member as [Use|Across].
  - exact (read_at _ _ _ _ _ Step t Keep Use).
  - exact (across_marked keep m p ri after p ltac:(unfold next; lia) Early Late t Keep Across).
Qed.

Lemma during_marked keep m calls p ri after :
  ri_call ri = RCallDuringReads ->
  instruction_marks keep m calls p ri ->
  past keep m p (before ri after) -> future keep m (next p) after ->
  In (S p) calls /\ marked keep m (S p) (before ri after).
Proof.
  intros Kind Step Early Late.
  pose proof (called_at _ _ _ _ _ Step) as Call. unfold call_marks in Call.
  rewrite Kind in Call. destruct Call as [Here More]. split; [exact Here|].
  intros t Keep Member. unfold before in Member. apply in_app_iff in Member as [Use|Across].
  - exact (bracket _ _ _ _ (S p) (read_at _ _ _ _ _ Step _ Keep Use)
      (More _ Keep Use) ltac:(lia)).
  - exact (across_marked keep m p ri after (S p) ltac:(unfold next; lia) Early Late t Keep Across).
Qed.


(** ## The validator's backward pass

    The validator needs only the live values that
    received registers. At each step we show that
    these values belong to the larger sets covered
    by the interval proof. *)

Definition middle rm ri live := nset_sub live (register_set rm (ri_defs ri)).
Definition prior rm ri live := nset_union (middle rm ri live) (register_set rm (ri_uses ri)).

Lemma prior_represents rm ri live after :
  represents rm live after -> represents rm (prior rm ri live) (before ri after).
Proof.
  intro Sub. unfold prior, middle, before.
  eapply represents_incl.
  - exact (represents_union _ _ _ _ _ (represents_mid _ _ _ (ri_defs ri) Sub)
      (registers_represent rm (ri_uses ri))).
  - intros t Member. rewrite in_app_iff in Member |- *. tauto.
Qed.

Lemma calls_checked keep m calls rm p ri after live :
  respects keep m calls rm -> instruction_marks keep m calls p ri ->
  past keep m p (before ri after) -> future keep m (next p) after ->
  represents rm live after ->
  call_mid_ok rm (ri_call ri) (middle rm ri live) /\
  call_pre_ok rm (ri_call ri) (prior rm ri live).
Proof.
  intros Valid Step Early Late Sub.
  destruct (ri_call ri) eqn:Call.
  - split; exact I.
  - split; [|exact I].
    pose proof (called_at _ _ _ _ _ Step) as At. unfold call_marks in At. rewrite Call in At.
    pose proof (across_marked keep m p ri after (S (S p)) ltac:(unfold next; lia)
      Early Late) as Marks.
    exact (marked_saved _ _ _ _ _ _ _ Valid Marks At (represents_mid _ _ _ _ Sub)).
  - split; [exact I|].
    destruct (during_marked _ _ _ _ _ _ Call Step Early Late) as [At Marks].
    exact (marked_saved _ _ _ _ _ _ _ Valid Marks At (prior_represents _ _ _ _ Sub)).
Qed.

Lemma instruction_checked keep m calls rm p ri after live :
  respects keep m calls rm -> instruction_marks keep m calls p ri ->
  past keep m p (before ri after) -> future keep m (next p) after ->
  represents rm live after ->
  check_rinsts_rev rm (domain rm) [ri] live = Some (prior rm ri live).
Proof.
  intros Valid Step Early Late Sub.
  pose proof (marked_apart _ _ _ _ _ _ _ Valid (definitions_marked _ _ _ _ _ _ Step Early Late)
    (represents_union _ _ _ _ _ Sub (registers_represent rm (ri_defs ri)))) as End.
  pose proof (marked_apart _ _ _ _ _ _ _ Valid (inputs_marked _ _ _ _ _ _ Step Early Late)
    (prior_represents _ _ _ _ Sub)) as Start.
  destruct (calls_checked _ _ _ _ _ _ _ _ Valid Step Early Late Sub) as [Mid Before].
  cbn [check_rinsts_rev]. fold (register_set rm (ri_defs ri)) (register_set rm (ri_uses ri)).
  fold (middle rm ri live) (prior rm ri live). rewrite End, Start.
  destruct (ri_call ri); cbn [call_mid_ok call_pre_ok] in *; now rewrite ?Mid, ?Before.
Qed.

Lemma check_more rm xs live end_set ys :
  check_rinsts_rev rm (domain rm) xs live = Some end_set ->
  check_rinsts_rev rm (domain rm) (xs ++ ys) live =
  check_rinsts_rev rm (domain rm) ys end_set.
Proof.
  revert live. induction xs as [|ri xs IH]; intros live Here.
  - injection Here as <-. reflexivity.
  - cbn [app check_rinsts_rev] in *.
    repeat match type of Here with
    | context[if ?test then None else _] => destruct test; [discriminate|]
    end. now apply IH.
Qed.

Theorem scan_checked keep m calls rm p ris tail live :
  respects keep m calls rm -> scan_marks keep m calls p ris ->
  past keep m p (insts_need ris tail) -> future keep m (jump_point p ris) tail ->
  represents rm live tail ->
  exists input, check_rinsts_rev rm (domain rm) (rev' ris) live = Some input /\
    represents rm input (insts_need ris tail).
Proof.
  intros Valid. revert p. induction ris as [|ri ris IH]; intros p Scan Early Last Sub.
  - exists live. exact (conj eq_refl Sub).
  - destruct Scan as [Step Rest].
    pose proof (defined_earlier _ _ _ _ _ (insts_need ris tail) Step Early) as Past.
    assert (AtNext : past keep m (next p) (insts_need ris tail)).
    { intros t Keep Here. destruct (Past t Keep Here) as (i & Hit & Le).
      exists i. split; [exact Hit|]. unfold next. lia. }
    destruct (IH _ Rest AtNext Last Sub) as (after & Pass & Needed).
    pose proof (used_later _ _ _ _ _ _ Rest Last) as Late.
    exists (prior rm ri after). split; [|exact (prior_represents _ _ _ _ Needed)].
    unfold rev' in *. rewrite <- rev_alt in Pass |- *. cbn [rev].
    rewrite (check_more _ _ _ _ _ Pass).
    exact (instruction_checked _ _ _ _ _ _ _ _ Valid Step Early Late Needed).
Qed.
