(** The optimizer can replace a new check with evidence
    from earlier ones. Neither word contains the other
    when their addresses differ. We prove that the search
    for a single source and the search for two endpoints
    both leave the second check in place. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate ValidFast.
From Backend Require Import CheckReuse CheckRenew Amd64Patch Amd64Overlay Amd64OverlayValid
  Amd64OverlayRenew Amd64TwinWords Amd64TwinValid Amd64TwinReuse.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition twin_blocks x d y ws := fn_blocks (twin_function x d y None ws).
Definition twin_once d := single_definitions_fast (twin_function 0 d 0 None []).
Definition twin_info d uses :=
  let fixed := build_names_info (twin_function 0 d 0 None []) in
  mkNamesInfo (ni_defs fixed) uses (ni_bases fixed) (ni_base_count fixed).

Lemma twin_definitions x d y ws :
  single_definitions_fast (twin_function x d y None ws) = twin_once d.
Proof. unfold single_definitions_fast. rewrite twin_defs. reflexivity. Qed.

Lemma twin_index x d y ws :
  exists uses, build_names_info (twin_function x d y None ws) = twin_info d uses.
Proof.
  assert (Defs : temp_defs (twin_function x d y None ws) =
                 temp_defs (twin_function 0 d 0 None [])).
  { unfold temp_defs.
    cbn [twin_function twin_insts fn_params fn_blocks map flat_map b_phis b_insts
         app inst_temp_defs flight second_check].
    rewrite mapped_empty by reflexivity. reflexivity. }
  unfold build_names_info. rewrite Defs.
  cbn [twin_function twin_insts fn_blocks fold_left b_insts app flight flight_offset second_check].
  match goal with
  | |- context[fold_left ?scan (map twin_store ws) ?acc] =>
      assert (Same : fold_left scan (map twin_store ws) acc = acc)
  end.
  { clear Defs. induction ws; [reflexivity|exact IHws]. }
  rewrite Same. eexists. reflexivity.
Qed.

Definition twin_candidates d :=
  [mkRenewSrc 0 (TAtom "entry") 0 (TAtom "chk0") 0 8 1 (TAtom "p") 0;
   mkRenewSrc 0 (TAtom "entry") 3 (TAtom "chk1") 0 8 1 (TAtom "a") d].

Lemma twin_renew_sources x d y ws uses :
  renew_sources (twin_info d uses) (twin_blocks x d y ws) over_depths =
    renew_sources (twin_info d uses) (twin_blocks 0 d 0 []) over_depths.
Proof.
  assert (Empty : forall j,
    block_renew_pairs (twin_info d uses) 0 (TAtom "entry") j (map twin_store ws) = []).
  { induction ws; [reflexivity|]. intro j. apply IHws. }
  unfold renew_sources.
  cbn [twin_blocks twin_function fn_blocks flat_map b_label b_insts].
  change (nm_find (TAtom "entry") over_depths) with (Some 0).
  cbn [block_renew_pairs twin_insts app flight second_check].
  rewrite Empty. reflexivity.
Qed.

Lemma candidate_lookup d uses :
  nm_find (root_key (operand Base))
    (renew_sources (twin_info d uses) (twin_blocks 0 d 0 []) over_depths) =
    Some (twin_candidates d).
Proof. destruct d; reflexivity. Qed.

(** ## The search at the second check

    The first word can supply at most one endpoint.
    At the second check, the second word cannot yet
    serve as its own proof. *)

Lemma twin_single dist d once :
  d <> 0 ->
  find_renew_source dist once over_doms nm_empty (twin_candidates d)
    (TAtom "entry") 3 (operand Derived) d 0 8 Write 1 = None.
Proof.
  intro Apart.
  assert (Miss : subsumes 0 8 Write 1 (0 + d) (8 + d) Write 1 = false).
  { destruct (subsumes _ _ _ _ _ _ _ _) eqn:E; [now apply shifted_word in E|reflexivity]. }
  destruct dist; cbn [find_renew_source first_some twin_candidates rs_k rs_lo rs_hi rs_al rs_p].
  - rewrite (proj2 (Z.eqb_neq _ _) Apart), Z.eqb_refl. reflexivity.
  - rewrite Z.sub_0_r, Miss. reflexivity.
  - rewrite Z.sub_0_r, Miss. reflexivity.
Qed.

Lemma twin_hull d once :
  d <> 0 ->
  hull_pair (twin_candidates d) nm_empty 3 (TAtom "entry") over_doms once
    (operand Derived) d 0 8 1 = None.
Proof.
  intro Apart. unfold hull_pair.
  cbn [flat_map twin_candidates rs_k rs_lo rs_hi rs_al rs_p].
  rewrite !Z.sub_0_r, !Z.add_0_l.
  destruct (0 <=? d) eqn:Lo; [|reflexivity].
  apply Z.leb_le in Lo.
  rewrite (proj2 (Z.leb_gt 0 (8 - 8 - d)) ltac:(lia)).
  destruct (d <=? 2 ^ 62); [|reflexivity].
  destruct (pointer_distance once (operand Derived) (Tmp (TAtom "p"))) as [dp|];
    [destruct (dp =? d)|]; reflexivity.
Qed.

(** ## Applying both passes

    The stores that follow the two checks cannot add
    renewal candidates. Each scan therefore produces
    an empty table of changes for the whole block. *)

Lemma twin_address d uses :
  base_of (twin_info d uses) (operand Derived) = (operand Base,d).
Proof. destruct d; reflexivity. Qed.

Lemma twin_first_pass dist uses x d y ws :
  d <> 0 ->
  renew_pass1 dist (twin_info d uses) (twin_once d)
    over_depths over_doms (twin_blocks x d y ws) = twin_blocks x d y ws.
Proof.
  intro Apart.
  set (sources := renew_sources (twin_info d uses) (twin_blocks 0 d 0 []) over_depths).
  assert (Tail : forall idx, pass1_insts dist (twin_info d uses) (twin_once d)
    over_doms sources (TAtom "entry") idx nm_empty nm_empty (map twin_store ws)
    = (nm_empty,nm_empty)).
  { induction ws; [reflexivity|]. intro j. apply IHws. }
  assert (No : pass1_insts dist (twin_info d uses) (twin_once d) over_doms sources
    (TAtom "entry") 0 nm_empty nm_empty (twin_insts x d y None ws) = (nm_empty,nm_empty)).
  { cbn [pass1_insts twin_insts app flight second_check renewal_check].
    change (Tmp (TAtom "a")) with (operand Derived).
    change (Tmp (TAtom "p")) with (operand Base).
    change (base_of (twin_info d uses) (operand Base)) with (operand Base,0).
    rewrite twin_address. unfold sources. rewrite candidate_lookup.
    assert (First : find_renew_source dist (twin_once d) over_doms nm_empty (twin_candidates d)
      (TAtom "entry") 0 (operand Base) 0 0 8 Write 1 = None).
    { destruct dist, d; reflexivity. }
    rewrite First.
    change (renewable_access (RawStore Wl 0 (Const x) (Tmp (TAtom "chk0")))
      (TAtom "chk0")) with true.
    cbn beta iota zeta.
    change (0 + 1 + 1 + 1) with 3.
    rewrite twin_single by exact Apart.
    exact (Tail 5). }
  unfold renew_pass1. rewrite twin_renew_sources. fold sources.
  change (preorder_blocks over_doms (twin_blocks x d y ws)) with (twin_blocks x d y ws).
  cbn [fold_left twin_blocks twin_function fn_blocks b_label b_insts].
  rewrite No. unfold apply_changes_blocks.
  cbn [map b_label b_insts]. rewrite unchanged_block. reflexivity.
Qed.

Lemma twin_second_pass uses x d y ws :
  d <> 0 ->
  hull_blocks (twin_info d uses) (twin_once d)
    over_depths over_doms (twin_blocks x d y ws) = twin_blocks x d y ws.
Proof.
  intro Apart.
  set (sources := renew_sources (twin_info d uses) (twin_blocks 0 d 0 []) over_depths).
  assert (Readers : renewing_readers (twin_blocks x d y ws) = nm_empty).
  { unfold renewing_readers. cbn [twin_blocks twin_function fn_blocks fold_left
        b_insts twin_insts app flight second_check].
    induction ws; [reflexivity|exact IHws]. }
  assert (Tail : forall idx, hull_insts (twin_info d uses) (twin_once d)
    over_doms sources nm_empty (TAtom "entry") idx nm_empty nm_empty (map twin_store ws)
    = (nm_empty,nm_empty)).
  { clear Readers. induction ws; [reflexivity|]. intro j. apply IHws. }
  assert (No : hull_insts (twin_info d uses) (twin_once d) over_doms sources nm_empty
    (TAtom "entry") 0 nm_empty nm_empty (twin_insts x d y None ws) = (nm_empty,nm_empty)).
  { cbn [hull_insts twin_insts app flight second_check renewal_check].
    change (Tmp (TAtom "a")) with (operand Derived).
    change (Tmp (TAtom "p")) with (operand Base).
    change (base_of (twin_info d uses) (operand Base)) with (operand Base,0).
    rewrite twin_address. unfold sources. rewrite candidate_lookup.
    change (hull_pair (twin_candidates d) nm_empty 0 (TAtom "entry") over_doms
      (twin_once d) (operand Base) 0 0 8 1) with (@None (name * name)).
    cbn beta iota zeta.
    match goal with
    | |- context[if ?test then (nm_empty,nm_empty) else (nm_empty,nm_empty)] =>
        change test with true
    end.
    cbn beta iota zeta.
    change (0 + 1 + 1 + 1) with 3.
    rewrite twin_hull by exact Apart.
    exact (Tail 5). }
  unfold hull_blocks. rewrite twin_renew_sources, Readers. fold sources.
  change (preorder_blocks over_doms (twin_blocks x d y ws)) with (twin_blocks x d y ws).
  cbn [fold_left twin_blocks twin_function fn_blocks b_label b_insts].
  rewrite No. unfold apply_changes_blocks.
  cbn [map b_label b_insts]. rewrite unchanged_block. reflexivity.
Qed.

Theorem twin_renewed dist x d y ws :
  d <> 0 ->
  renew_checks_func dist (twin_function x d y None ws) = twin_function x d y None ws.
Proof.
  intro Apart. unfold renew_checks_func. destruct (_ || _); [reflexivity|].
  fold (twin_blocks x d y ws).
  change (dom_depths_intervals (twin_blocks x d y ws)) with (Some (over_depths, over_doms)).
  cbn beta iota zeta. rewrite twin_definitions.
  destruct (twin_index x d y ws) as (uses & Index).
  rewrite Index, twin_first_pass by exact Apart. destruct dist; [reflexivity|reflexivity|].
  rewrite twin_second_pass by exact Apart. reflexivity.
Qed.
