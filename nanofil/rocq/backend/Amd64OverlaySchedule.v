(** Scheduling can enlarge a check when a later access
    will need more bytes. Here every store fits inside
    the first word. We follow the backward scan and bound
    the [[need]] that it brings to the first check. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate ValidFast.
From Backend Require Import CheckRenew Schedule Amd64Patch Amd64Overlay Amd64OverlayRenew.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition word_proven := nm_add (TAtom "chk0") (Tmp (TAtom "p")) nm_empty.
Definition word_needs ns := ns = [] \/ exists h : Z, h <= 8 /\ ns = [(TAtom "p",h)].

Lemma overlay_proven x d fs :
  build_proven (over_once d) (over_blocks x d fs) = word_proven.
Proof.
  unfold build_proven.
  cbn [over_blocks over_function fn_blocks over_insts b_insts fold_left app flight].
  induction fs; [reflexivity|exact IHfs].
Qed.

Lemma store_needs d f ns :
  inside 8 f -> word_needs ns ->
  word_needs (need_before (over_once d) word_proven (over_store f) ns).
Proof.
  intros [_ Hi] Needs.
  assert (Step : need_before (over_once d) word_proven (over_store f) ns =
    raise_need (over_once d) (field_off f) (width_bytes (field_width (field_kind f)))
      ns (Tmp (TAtom "p"),(0,0))).
  { destruct f as [[] off v]; reflexivity. }
  rewrite Step.
  unfold raise_need.
  change (exact_base (over_once d) (Tmp (TAtom "p"),(0,0)))
    with (Some (TAtom "p",0)).
  cbn beta iota zeta. rewrite Z.add_0_l.
  destruct (_ && _); [|exact Needs].
  destruct Needs as [->|(h & Bound & ->)].
  - right. eexists. split; [exact Hi|reflexivity].
  - change (lookup (TAtom "p") [(TAtom "p",h)]) with (Some h).
    cbn beta iota zeta.
    destruct (_ <=? _); right; eexists.
    + split; [exact Bound|reflexivity].
    + split; [exact Hi|reflexivity].
Qed.


Lemma backward_stores d fs :
  Forall (inside 8) fs ->
  forall rest after next acc, word_needs after ->
  exists ns later,
    word_needs ns /\
    need_walk (over_once d) word_proven (map over_store fs ++ rest) after next acc =
    need_walk (over_once d) word_proven rest ns later (rev (map over_store fs) ++ acc).
Proof.
  intro Good. induction Good as [|f fs InRange Good IH]; intros rest after next acc Needs.
  - exists after,next. split; [assumption|reflexivity].
  - destruct (IH rest _ (Some after) (over_store f :: acc)
                (store_needs d f after InRange Needs)) as (ns & later & Bound & Same).
    exists ns,later. split; [assumption|].
    cbn [map rev app need_walk]. rewrite <- app_assoc. exact Same.
Qed.

(** ## The decision to widen

    The addition defines the derived pointer. It does
    not kill a need on the argument. If that need is
    present when the pass reaches the check, it still
    asks for at most eight bytes. *)

Lemma keep_check d ns :
  word_needs ns ->
  forall x tail,
  widened_inst (over_once d) (Some (del (TAtom "a") ns))
    (RawStore Wl 0 (Const x) (Tmp (TAtom "chk0")) :: tail)
    (Let (TAtom "chk0") A (Check 0 8 Write 1) [Tmp (TAtom "p")]) =
    Let (TAtom "chk0") A (Check 0 8 Write 1) [Tmp (TAtom "p")].
Proof.
  intros [->|(h & Bound & ->)] x tail; [reflexivity|].
  change ((if (8 <? h - 0) && (h - 0 - 0 <=? 2147483647)
           then Let (TAtom "chk0") A (CheckAhead 0 (h - 0) Write 1 8) [Tmp (TAtom "p")]
           else Let (TAtom "chk0") A (Check 0 8 Write 1) [Tmp (TAtom "p")]) =
          Let (TAtom "chk0") A (Check 0 8 Write 1) [Tmp (TAtom "p")]).
  rewrite !Z.sub_0_r, (proj2 (Z.ltb_ge _ _) Bound). reflexivity.
Qed.

Lemma no_widen x d fs :
  Forall (inside 8) fs -> widened_func (over_function x d fs) = over_function x d fs.
Proof.
  intro Good. unfold widened_func. destruct (_ || _); [reflexivity|].
  rewrite over_definitions. fold (over_blocks x d fs). rewrite overlay_proven.
  cbn [over_blocks over_function fn_blocks rev fold_left app].
  unfold widened_block. cbn [b_jump jump_targets map b_insts ahead_meet].
  change (over_insts x d fs) with (over_insts x d [] ++ map over_store fs).
  rewrite rev_app_distr, <- map_rev.
  destruct (backward_stores d (rev fs) (Forall_rev Good)
    (rev (over_insts x d [])) [] None [] (or_introl eq_refl))
    as (ns & later & Bound & Walk).
  match goal with
  | Walk : ?lhs = _ |- context[need_walk ?a ?b ?c ?start ?next ?acc] =>
      change (need_walk a b c start next acc) with lhs
  end.
  rewrite Walk, app_nil_r, map_rev, rev_involutive.
  cbn [over_insts app flight rev map need_walk].
  change (need_before (over_once d) word_proven (flight d) ns)
    with (del (TAtom "a") ns).
  change (widened_inst (over_once d) later (map over_store fs) (flight d)) with (flight d).
  change (widened_inst (over_once d) (Some ns) (flight d :: map over_store fs)
      (RawStore Wl 0 (Const x) (Tmp (TAtom "chk0")))) with
      (RawStore Wl 0 (Const x) (Tmp (TAtom "chk0"))).
  rewrite keep_check by assumption. reflexivity.
Qed.


Lemma over_scheduled x d fs :
  Forall (inside 8) fs ->
  schedule_checks_func (over_function x d fs) = over_function x d fs.
Proof.
  intro Good. unfold schedule_checks_func. rewrite no_widen by exact Good.
  rewrite over_renewed. unfold repointed_func.
  assert (Same : moved_pairs_insts (map over_store fs) (map over_store fs) = []).
  { clear Good. induction fs; [reflexivity|exact IHfs]. }
  cbn [over_function fn_blocks moved_pairs_blocks b_insts over_insts app
       moved_pairs_insts flight].
  rewrite Same. reflexivity.
Qed.
