(** The interval builder separates reads and writes
    even within a single instruction. A call may
    happen after all reads or while arguments are
    still needed. We prove that the scan marks both
    kinds of call in the right place. *)

From Stdlib Require Import List Bool ZArith Lia Sorting.Sorted.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Plan Regs RegsProof LivenessRounds LivenessSweep LivenessCells RegsLiveSets RegsLiveTotal RegsGenKill RegsLiveFixed RegsLivePaths
  RegsColorChoice RegsColorSafe RegsCandidates RegsIntervalPoints.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition marked keep m p xs :=
  forall t, kept keep t -> In t xs -> covers m t p.

Lemma marked_incl keep m m' p xs :
  extends m m' -> marked keep m p xs -> marked keep m' p xs.
Proof.
  intros Grow All t Kept Member. exact (Grow _ _ (All t Kept Member)).
Qed.

Lemma mark_kept keep m p xs :
  ordered m ->
  let new := touch_list_lo_hi p (filter_keep_acc keep xs []) m in
  ordered new /\ extends m new /\ marked keep new p xs.
Proof.
  intro Good.
  destruct (list_marks p (filter_keep_acc keep xs []) _ Good) as [Ok [Grow All]].
  split; [exact Ok|]. split; [exact Grow|].
  intros t Kept Here. apply All. now apply filter_selected.
Qed.

Definition call_marks keep m (calls : list nat) p ri :=
  match ri_call ri with
  | RCallNone => True
  | RCallAfterReads => In (S (S p)) calls
  | RCallDuringReads => In (S p) calls /\ marked keep m (S (S p)) (ri_uses ri)
  end.

Record instruction_marks keep m calls p ri : Prop := {
  read_at : marked keep m p (ri_uses ri);
  written_at : marked keep m (S (S (S p))) (ri_defs ri);
  called_at : call_marks keep m calls p ri
}.

Definition next p := S (S (S (S p))).

Fixpoint jump_point p (ris : list rinst) :=
  match ris with
  | [] => p
  | _ :: rest => jump_point (next p) rest
  end.

Fixpoint scan_marks keep m calls p ris :=
  match ris with
  | [] => True
  | ri :: rest => instruction_marks keep m calls p ri /\ scan_marks keep m calls (next p) rest
  end.

Lemma extend_instruction keep m calls m' calls' p ri :
  extends m m' -> incl calls calls' ->
  instruction_marks keep m calls p ri -> instruction_marks keep m' calls' p ri.
Proof.
  intros Grow Later [Read Write Call]. constructor.
  - exact (marked_incl _ _ _ _ _ Grow Read).
  - exact (marked_incl _ _ _ _ _ Grow Write).
  - unfold call_marks in *. destruct (ri_call ri); [exact I|now apply Later|].
    destruct Call as [Here Used]. split; [now apply Later|exact (marked_incl _ _ _ _ _ Grow Used)].
Qed.

Lemma extend_scan keep m calls m' calls' p ris :
  extends m m' -> incl calls calls' ->
  scan_marks keep m calls p ris -> scan_marks keep m' calls' p ris.
Proof.
  intros Grow Later. revert p. induction ris as [|ri ris IH]; intros p Scan; [exact I|].
  destruct Scan as [First Rest]. split.
  - exact (extend_instruction _ _ _ _ _ _ _ Grow Later First).
  - now apply IH.
Qed.

(** ## The four points

    Every input is read at the first point. If a
    call can intervene, we mark the inputs again
    after the first possible call point. The last
    point is always the definition. *)

Definition record_operands keep m p ri :=
  let uses := filter_keep_acc keep (ri_uses ri) [] in
  let first := touch_list_lo_hi p uses m in
  let last := match ri_call ri with
              | RCallDuringReads => touch_list_lo_hi (S (S p)) uses first
              | _ => first
              end in
  touch_list_lo_hi (S (S (S p))) (filter_keep_acc keep (ri_defs ri) []) last.

Definition record_call (calls : list nat) p ri :=
  match ri_call ri with
  | RCallNone => calls
  | RCallAfterReads => S (S p) :: calls
  | RCallDuringReads => S (S p) :: S p :: calls
  end.

Lemma record_spec keep m calls p ri :
  ordered m ->
  let after := record_operands keep m p ri in
  let more := record_call calls p ri in
  ordered after /\ extends m after /\ incl calls more /\ instruction_marks keep after more p ri.
Proof.
  intro Good. unfold record_operands, record_call.
  destruct (mark_kept keep _ p (ri_uses ri) Good) as [Ready [Grow Used]].
  destruct (ri_call ri) eqn:Call.
  - destruct (mark_kept keep _ (S (S (S p))) (ri_defs ri) Ready) as [Ok [More Wrote]].
    split; [exact Ok|]. split; [exact (extends_trans _ _ _ Grow More)|].
    split; [apply incl_refl|]. constructor.
    + exact (marked_incl _ _ _ _ _ More Used).
    + exact Wrote.
    + unfold call_marks. now rewrite Call.
  - destruct (mark_kept keep _ (S (S (S p))) (ri_defs ri) Ready) as [Ok [More Wrote]].
    split; [exact Ok|]. split; [exact (extends_trans _ _ _ Grow More)|].
    split; [apply incl_tl, incl_refl|]. constructor.
    + exact (marked_incl _ _ _ _ _ More Used).
    + exact Wrote.
    + unfold call_marks. rewrite Call. now left.
  - destruct (mark_kept keep _ (S (S p)) (ri_uses ri) Ready) as [Mid [Next Again]].
    destruct (mark_kept keep _ (S (S (S p))) (ri_defs ri) Mid) as [Ok [More Wrote]].
    pose proof (extends_trans _ _ _ Next More) as Both.
    split; [exact Ok|]. split; [exact (extends_trans _ _ _ Grow Both)|].
    split; [apply incl_tl, incl_tl, incl_refl|]. constructor.
    + exact (marked_incl _ _ _ _ _ Both Used).
    + exact Wrote.
    + unfold call_marks. rewrite Call. split; [right; now left|exact (marked_incl _ _ _ _ _ More Again)].
Qed.


Theorem scan_spec keep p ris m calls :
  ordered m ->
  let '(end_point,after,more) := scan_rinsts_points keep p ris m calls in
  end_point = jump_point p ris /\ ordered after /\
  extends m after /\ incl calls more /\ scan_marks keep after more p ris.
Proof.
  revert p m calls.
  induction ris as [|ri ris IH]; intros p m calls Good.
  - cbn [scan_rinsts_points jump_point scan_marks]. split; [reflexivity|].
    split; [exact Good|]. split; [apply extends_refl|]. split; [apply incl_refl|exact I].
  - destruct (record_spec keep m calls p ri Good) as [Ok [Grow [Added Step]]].
    cbn [scan_rinsts_points jump_point]. fold (record_operands keep m p ri)
      (record_call calls p ri) (next p).
    specialize (IH (next p) _ (record_call calls p ri) Ok).
    destruct (scan_rinsts_points _ _ _ _ _) as [[at_end after] more].
    destruct IH as [Stop [Ready [Tail [Later Rest]]]].
    split; [exact Stop|]. split; [exact Ready|]. split; [exact (extends_trans _ _ _ Grow Tail)|].
    split; [exact (fun i H => Later i (Added i H))|].
    split; [|exact Rest]. exact (extend_instruction _ _ _ _ _ _ _ Tail Later Step).
Qed.
