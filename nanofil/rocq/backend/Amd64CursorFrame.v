(** The interpreter keeps a whole list of [[live-fact|live facts]]
    in its proof of safety. We show how to read the small
    witness for one instruction from that invariant. The
    machine transfer theorem can also use the witness directly. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Ops Semantics
  Runtime Identity Validate Coverage Walk Sites Evidence Chain Single Invariant.
From Backend Require Import Amd64ReusePosition Amd64ReuseCursor Amd64ReusedEvidence
  Amd64StaticUses Amd64RawAuthority Amd64CursorPermission.
Import ListNotations.
Local Open Scope Z_scope.

(** ## The supporting spans

    An extra span has to occur among the ranges that the
    validator translated to the chosen pointer. The interpreter
    can therefore recover its permission from the corresponding
    fact in the frame. *)

Local Lemma picked_member test spans s :
  In s (pick_span test spans) -> In s spans.
Proof.
  unfold pick_span. destruct (find test spans) eqn:Found; [|contradiction].
  intros [<-|[]]. exact (proj1 (find_some _ _ Found)).
Qed.

Lemma hull_member off n need spans s :
  In s (hull_spans off n need spans) -> In s spans.
Proof.
  unfold hull_spans. rewrite !in_app_iff.
  intros [Left|[Right|W]].
  - exact (picked_member _ _ _ Left).
  - exact (picked_member _ _ _ Right).
  - destruct need; [contradiction|exact (picked_member _ _ _ W)].
Qed.

(** The validator uses distances between pointers only where
    it can identify their definitions. The dominance proof
    accounts for those definitions on each incoming path. *)
Local Lemma frame_hull ge md fr m b k raw q x off need live fa pp :
  let f := fr_fn fr in
  checked_module md -> In (IFunc f) md ->
  is_reachable (fn_doms f) (b_label b) = true ->
  scope_plain ge fr m -> point_site f (fr_at fr) = Some (b_label b,Z.of_nat k) ->
  live_dom f (b_label b) k live -> facts_hold ge m (fr_env fr) live ->
  In fa live -> value_x ge (fr_env fr) P (f_p fa) = Some (WPtr pp) ->
  hull_covered raw q (f_p fa) (f_lo fa) (f_al fa) live (s_once (fn_src md f)) = true ->
  forallb (cursor_tests m pp) (hull_spans off (fst (access_size_align x)) need
    (translated_spans (f_p fa) live (s_once (fn_src md f)))) = true.
Proof.
  intros f Md Fn Reach Scope Site Dom Live InLive Pointer Hull.
  destruct (fn_src_cases md f) as [[_ E]|[_ E]]; rewrite E in Hull |- *;
    cbn [s_once] in Hull |- *.
  - rewrite hull_covered_nil in Hull. discriminate.
  - apply forallb_forall. intros [[lo hi] r] Member.
    destruct (hull_span_passes ge md fr m (b_label b) (Z.of_nat k)
      Md Fn Reach Scope Site live (f_p fa) pp lo hi r Live (Dom Reach)
      Pointer (fun y => Dom Reach fa y InLive) (hull_member _ _ _ _ _ Member))
      as (_ & _ & al & Pass).
    apply cursor_test_ok. exact (cap_access_align_one _ _ _ _ _ _ Pass).
Qed.

(** ## From an interpreter frame to a witness

    A single covering check needs only the interpreter's
    cursor at this instruction. We ask for scope and static
    reachability only when a hull uses other pointers. *)

Theorem cursor_from_frame ge md fr m b k raw rest q x off need fa extra :
  let f := fr_fn fr in
  frame_cursor ge md fr m -> fr_doomed fr = None ->
  fr_at fr = Exec (b_label b) (raw :: rest) (b_jump b) ->
  find_block (b_label b) (fn_blocks f) = Some b ->
  skipn k (b_insts b) = raw :: rest ->
  raw_access raw = Some (q,x,off,need) ->
  cursor_witness md f b k = Some (fa,extra) ->
  (extra <> [] -> checked_module md /\ In (IFunc f) md /\
    is_reachable (fn_doms f) (b_label b) = true /\ scope_plain ge fr m) ->
  exists pp,
    lookup q (fr_env fr) = Some (WPtr pp) /\
    value_x ge (fr_env fr) P (f_p fa) = Some (WPtr pp) /\
    cursor_accepts m pp fa extra = true.
Proof.
  intros f Cursor Clear At Found Here Raw Witness More.
  destruct (proj1 (cursor_selected _ _ _ _ _ _ _ _ _ _ _ _ Here Raw) Witness)
    as (live & Index & Fact & Ranges).
  destruct (skipn_cons _ _ _ _ _ Here) as [_ [_ Bound]].
  pose proof (cursor_at _ _ _ _ _ _ _ _ Cursor Clear At Found Here ltac:(lia)) as Holds.
  fold f in Holds. rewrite Index in Holds. cbn [cursor_holds] in Holds.
  destruct (fact_of_in _ _ _ Fact) as [Member Name].
  destruct (Holds _ Member) as (pp & Lookup & Pointer & Pass). rewrite Name in Lookup.
  exists pp. split; [exact Lookup|]. split; [exact Pointer|].
  unfold cursor_accepts. rewrite andb_true_iff, cursor_test_ok. split; [exact Pass|].
  destruct extra as [|s tail].
  - reflexivity.
  - destruct (More ltac:(discriminate)) as (Md & Fn & Reach & Scope).
    unfold cursor_ranges in Ranges.
    destruct (covered_access _ _ _ _ _ _); [discriminate|].
    destruct (hull_covered _ _ _ _ _ _ _) eqn:Hull; [|discriminate].
    injection Ranges as Eq. rewrite <- Eq.
    destruct (validated_position _ _ _ _ _ _ Md Fn (proj1 (find_block_in _ _ _ Found)) Here)
      as (entry & current & out & _ & Position & _ & _ & Dom & _).
    rewrite Index in Position. injection Position as <- _.
    assert (Point : point_site f (fr_at fr) = Some (b_label b,Z.of_nat k)).
    { rewrite At, <- Here. apply point_site_exec; [exact Found|lia]. }
    exact (frame_hull ge md fr m b k raw q x off need live fa pp
      Md Fn Reach Scope Point Dom Holds Member Pointer Hull).
Qed.

(** In the other direction, a witness and two bindings
    suffice for the permission used by the IR safety proof.
    No invariant about the rest of the environment is needed. *)
Theorem cursor_raw_permission ge md fr m b k raw rest q x off need fa extra pp :
  skipn k (b_insts b) = raw :: rest ->
  raw_access raw = Some (q,x,off,need) ->
  cursor_witness md (fr_fn fr) b k = Some (fa,extra) ->
  lookup q (fr_env fr) = Some (WPtr pp) ->
  value_x ge (fr_env fr) P (f_p fa) = Some (WPtr pp) ->
  objects_fit (cursor_regions m (ptr_cap pp)) ->
  cursor_accepts m pp fa extra = true ->
  raw_permission ge fr m q x off need (f_p fa) pp /\
  forall why, inst_step ge fr m raw <> Some (IStop (Unchecked why)).
Proof.
  intros Here Raw Witness Q Pointer Fit Accepted.
  pose proof (cursor_permission_local _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Here Raw Witness Fit Accepted) as Permit.
  split; [exact (conj Q (conj Pointer Permit))|].
  intros why. exact (access_ok_not_unchecked _ _ _ _ _ _ _ _ _ _ Raw Q Permit).
Qed.
