(** A [[half_check|half check]] needs a bound from an
    earlier check. In a block with only the initial check
    there is no such source. The loop passes also leave
    this function alone because its block ends in a return. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate ValidFast.
From Backend Require Import CheckGuard CheckHoist HalfCheck Amd64Patch Amd64Overlay
  Amd64OverlayRenew.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Lemma over_half_sources x d fs :
  half_sources (over_function x d fs) (over_once d) over_doms =
  half_sources (over_function 0 d []) (over_once d) over_doms.
Proof.
  assert (Empty : forall j,
    block_source_pairs (over_once d) (once_set (over_once d)) 0 (TAtom "entry") j
      (map over_store fs) = []).
  { induction fs; [reflexivity|]. intro j. apply IHfs. }
  unfold half_sources, half_source_pairs.
  cbn [over_function fn_blocks flat_map b_label b_insts].
  change (nm_find (TAtom "entry") over_doms) with (Some (0,0)).
  cbn [block_source_pairs over_insts app flight].
  rewrite Empty. reflexivity.
Qed.

Lemma over_half x d fs :
  half_checks_func (over_function x d fs) = over_function x d fs.
Proof.
  unfold half_checks_func. destruct (setjmp_func _); [reflexivity|].
  change (block_intervals (fn_blocks (over_function x d fs))) with (Some over_doms).
  cbn beta iota zeta. rewrite over_definitions, over_half_sources.
  set (sources := half_sources (over_function 0 d []) (over_once d) over_doms).
  assert (Same : forall j,
    half_insts (over_once d) over_doms sources (TAtom "entry") j (map over_store fs) =
      map over_store fs).
  { induction fs; [reflexivity|].
    intro j. cbn [map half_insts over_store]. rewrite IHfs. reflexivity. }
  assert (All : half_insts (over_once d) over_doms sources (TAtom "entry") 0
    (over_insts x d fs) = over_insts x d fs).
  { change (over_insts x d fs) with (over_insts x d [] ++ map over_store fs).
    change (over_insts x d [] ++
      half_insts (over_once d) over_doms sources (TAtom "entry") 3 (map over_store fs) =
      over_insts x d [] ++ map over_store fs).
    now rewrite Same. }
  cbn [over_function fn_blocks map b_insts b_label].
  rewrite All. reflexivity.
Qed.

Lemma over_guard x d fs :
  guard_checks_func (over_function x d fs) = over_function x d fs.
Proof.
  unfold guard_checks_func. destruct (_ || _); reflexivity.
Qed.

Lemma over_hoist x d fs :
  hoist_checks_func (over_function x d fs) = over_function x d fs.
Proof.
  unfold hoist_checks_func. destruct (_ || _); reflexivity.
Qed.
