(** Once every store uses the first check, renewal
    cannot shorten the code further. Its only candidate
    is the check itself, and a check cannot precede itself.
    We show this for both the single-source search and
    the search for two checks that cover a range. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate ValidFast.
From Backend Require Import CheckReuse CheckRenew Amd64Patch Amd64Overlay Amd64OverlayValid.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition over_blocks x d fs := fn_blocks (over_function x d fs).
Definition over_once d := single_definitions_fast (over_function 0 d []).
Definition over_info d uses :=
  let fixed := build_names_info (over_function 0 d []) in
  mkNamesInfo (ni_defs fixed) uses (ni_bases fixed) (ni_base_count fixed).

Lemma over_definitions x d fs :
  single_definitions_fast (over_function x d fs) = over_once d.
Proof.
  unfold single_definitions_fast, all_defs.
  cbn [over_function over_insts fn_params fn_blocks map flat_map
       b_phis b_insts app inst_temp_defs flight].
  rewrite mapped_empty by reflexivity. reflexivity.
Qed.

Lemma over_index x d fs :
  exists uses, build_names_info (over_function x d fs) = over_info d uses.
Proof.
  assert (Defs : temp_defs (over_function x d fs) = temp_defs (over_function 0 0 [])).
  { unfold temp_defs.
    cbn [over_function over_insts fn_params fn_blocks map flat_map b_phis b_insts
         app inst_temp_defs flight].
    rewrite mapped_empty by reflexivity. reflexivity. }
  unfold build_names_info. rewrite Defs.
  cbn [over_function over_insts fn_blocks fold_left b_insts app flight flight_offset].
  match goal with
  | |- context[fold_left ?scan (map over_store fs) ?acc] =>
      assert (Same : fold_left scan (map over_store fs) acc = acc)
  end.
  { clear Defs. induction fs; [reflexivity|exact IHfs]. }
  rewrite Same. eexists. reflexivity.
Qed.

Definition over_doms := nm_add (TAtom "entry") (0,0) nm_empty.
Definition over_depths := nm_add (TAtom "entry") 0 nm_empty.

Lemma over_tree x d fs :
  dom_depths_intervals (over_blocks x d fs) = Some (over_depths, over_doms).
Proof. reflexivity. Qed.

Lemma over_sources x d fs uses :
  renew_sources (over_info d uses) (over_blocks x d fs) over_depths =
  renew_sources (over_info d uses) (over_blocks 0 d []) over_depths.
Proof.
  assert (Empty : forall j,
    block_renew_pairs (over_info d uses) 0 (TAtom "entry") j (map over_store fs) = []).
  { induction fs; [reflexivity|]. intro j. apply IHfs. }
  unfold renew_sources.
  cbn [over_blocks over_function fn_blocks flat_map b_label b_insts].
  change (nm_find (TAtom "entry") over_depths) with (Some 0).
  cbn [block_renew_pairs over_insts app flight].
  rewrite Empty. reflexivity.
Qed.


(** ## Scanning for replacements

    The only check is at index zero. Neither search can
    select its own position. After the addition there are
    just stores, so the change table stays empty. *)

Lemma unchanged_block l j ins :
  apply_changes_insts l nm_empty j ins = ins.
Proof.
  revert j. induction ins as [|i ins IH]; intro j; [reflexivity|].
  cbn [apply_changes_insts]. rewrite nm_find_empty, IH. reflexivity.
Qed.

Lemma no_renewal dist uses x d fs :
  renew_pass1 dist (over_info d uses) (over_once d)
    over_depths over_doms (over_blocks x d fs) = over_blocks x d fs.
Proof.
  set (sources := renew_sources (over_info d uses) (over_blocks 0 d []) over_depths).
  assert (Tail : forall idx, pass1_insts dist (over_info d uses) (over_once d)
    over_doms sources (TAtom "entry") idx nm_empty nm_empty (map over_store fs)
    = (nm_empty,nm_empty)).
  { induction fs; [reflexivity|]. intro j. apply IHfs. }
  assert (No : pass1_insts dist (over_info d uses) (over_once d) over_doms sources
    (TAtom "entry") 0 nm_empty nm_empty (over_insts x d fs) = (nm_empty,nm_empty)).
  { destruct dist; exact (Tail 3). }
  unfold renew_pass1. rewrite over_sources. fold sources.
  change (preorder_blocks over_doms (over_blocks x d fs)) with (over_blocks x d fs).
  cbn [fold_left over_blocks over_function fn_blocks b_label b_insts].
  rewrite No. unfold apply_changes_blocks.
  cbn [map b_label b_insts]. rewrite unchanged_block. reflexivity.
Qed.

Lemma no_hull uses x d fs :
  hull_blocks (over_info d uses) (over_once d)
    over_depths over_doms (over_blocks x d fs) = over_blocks x d fs.
Proof.
  set (sources := renew_sources (over_info d uses) (over_blocks 0 d []) over_depths).
  assert (Readers : renewing_readers (over_blocks x d fs) = nm_empty).
  { unfold renewing_readers. cbn [over_blocks over_function fn_blocks fold_left
        b_insts over_insts app flight].
    induction fs; [reflexivity|exact IHfs]. }
  assert (Tail : forall idx, hull_insts (over_info d uses) (over_once d)
    over_doms sources nm_empty (TAtom "entry") idx nm_empty nm_empty (map over_store fs)
    = (nm_empty,nm_empty)).
  { clear Readers. induction fs; [reflexivity|]. intro j. apply IHfs. }
  assert (No : hull_insts (over_info d uses) (over_once d) over_doms sources nm_empty
    (TAtom "entry") 0 nm_empty nm_empty (over_insts x d fs) = (nm_empty,nm_empty)).
  { exact (Tail 3). }
  unfold hull_blocks. rewrite over_sources, Readers. fold sources.
  change (preorder_blocks over_doms (over_blocks x d fs)) with (over_blocks x d fs).
  cbn [fold_left over_blocks over_function fn_blocks b_label b_insts].
  rewrite No. unfold apply_changes_blocks.
  cbn [map b_label b_insts]. rewrite unchanged_block. reflexivity.
Qed.

Lemma over_renewed dist x d fs :
  renew_checks_func dist (over_function x d fs) = over_function x d fs.
Proof.
  unfold renew_checks_func. destruct (_ || _); [reflexivity|].
  fold (over_blocks x d fs). rewrite over_tree, over_definitions.
  destruct (over_index x d fs) as (uses & Index).
  rewrite Index, no_renewal. destruct dist; [reflexivity|reflexivity|].
  rewrite no_hull. reflexivity.
Qed.
