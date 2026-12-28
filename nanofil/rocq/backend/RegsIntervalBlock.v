(** All the intervals needed to validate a block
    are present in its forward scan. A value live at
    the jump either comes from the header or has a
    definition in the body. Its last mark can be on
    an outgoing edge. *)

From Stdlib Require Import List Bool ZArith Lia Sorting.Sorted.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Plan Regs RegsProof LivenessRounds LivenessSweep LivenessCells RegsLiveSets RegsLiveTotal RegsGenKill RegsLiveFixed RegsLivePaths
  RegsColorChoice RegsColorSafe RegsCandidates RegsIntervalPoints RegsIntervalScan RegsColorCheck RegsIntervalBody RegsIntervalEdges.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition jump_inputs out b := rb_jump_uses b ++ nset_at (rb_idx b) out.
Definition body_inputs out b := insts_need (rb_insts b) (jump_inputs out b).

Lemma header_inputs keep bs lin out across b t :
  rblocks_wf bs -> rblock_liveness keep bs = Some (lin,out,across) -> In b bs ->
  kept keep t -> In t (body_inputs out b) \/ In t (phi_defs_raw (rb_phis b)) ->
  In t (header keep lin b).
Proof.
  intros Graph Live Member Keep Need.
  pose proof (liveness_solved _ _ _ _ _ (proj1 Graph) Live) as Solved.
  apply (proj2 (header_spec _ _ b (sorted_in _ _ _ _ _ Solved)) t).
  destruct (in_dec Nat.eq_dec t (phi_defs_raw (rb_phis b))) as [Phi|Other].
  - now right.
  - left. apply (demanded_live _ _ _ _ _ _ _ Graph Live Member).
    split; [exact Keep|]. unfold demanded. apply live_without_list_in.
    unfold body_inputs, jump_inputs in Need. tauto.
Qed.

Lemma prior_at_jump keep m calls p ris tail :
  scan_marks keep m calls p ris -> past keep m p (insts_need ris tail) ->
  past keep m (jump_point p ris) tail.
Proof.
  revert p. induction ris as [|ri ris IH]; intros p Scan Early; [exact Early|].
  destruct Scan as [Step More]. apply (IH _ More).
  pose proof (defined_earlier _ _ _ _ _ (insts_need ris tail) Step Early) as Past.
  intros t Keep Here. destruct (Past _ Keep Here) as (i & Hit & Le).
  exists i. split; [exact Hit|]. unfold next. lia.
Qed.

Lemma later_at_jump keep bs lin out across b m p :
  solved keep bs lin out across -> In b bs ->
  marked keep m p (rb_jump_uses b) ->
  (forall t, on_edge keep (blocks_of bs) (rb_idx b) (rb_succs b) t -> covers m t (S p)) ->
  (forall t, In t (nset_at (rb_idx b) across) -> covers m t (S (S (S p)))) ->
  future keep m p (jump_inputs out b).
Proof.
  intros Solved Member Uses Phi Cross t Keep Need. apply in_app_iff in Need as [Use|AtEnd].
  - exists p. split; [now apply Uses|lia].
  - rewrite (outgoing _ _ _ _ _ Solved _ Member) in AtEnd.
    destruct (at_end_spec keep (blocks_of bs) _ b
      (sorted_in _ _ _ _ _ Solved)) as (_ & _ & Exit & Across).
    apply Exit in AtEnd as [Live|Read].
    + exists (S (S (S p))). split; [|lia]. apply Cross.
      rewrite (crossing _ _ _ _ _ Solved _ Member). now apply Across.
    + exists (S p). split; [now apply Phi|lia].
Qed.


(** ## The block certificate

    The marks at entry include the phi destinations.
    At the entry to the function the allocator
    also separates the parameters, including the ones
    the body never reads. *)

Record block_marks keep blocks lin out b p m calls polls : Prop := {
  start_marks : marked keep m p (header keep lin b);
  body_marks : scan_marks keep m calls (S p) (rb_insts b);
  jump_marks : marked keep m (jump_point (S p) (rb_insts b)) (jump_inputs out b);
  poll_flags : flagged keep blocks lin (rb_succs b) polls
}.

Definition initial_marks keep lin b params (first : bool) :=
  if first then nset_union (header keep lin b) params else header keep lin b.

Definition empty_points : marks := ZMap.empty (nat * nat).

Lemma start_block keep lin b params first p :
  zmap_pts_wf lin -> pts_wf 0 params ->
  let m := touch_list_lo_hi p (initial_marks keep lin b params first) empty_points in
  ordered m /\ marked keep m p (header keep lin b) /\
  (first = true -> forall t, In t params -> covers m t p).
Proof.
  intros Good Sorted.
  assert (Empty : ordered empty_points).
  { intros t a h. unfold zmap_find_nat, empty_points. rewrite ZF.empty_o. discriminate. }
  destruct (list_marks p (initial_marks keep lin b params first) _ Empty)
    as (Ready & _ & All).
  split; [exact Ready|].
  pose proof (proj2 (nset_union_spec _ _ (proj1 (header_spec keep lin b Good)) Sorted)) as Union.
  split.
  - intros t Keep Here. apply All. unfold initial_marks. destruct first; [apply Union; now left|exact Here].
  - intros -> t Here. apply All. unfold initial_marks. apply Union. now right.
Qed.

Lemma header_past keep bs lin out across b m p :
  rblocks_wf bs -> rblock_liveness keep bs = Some (lin,out,across) -> In b bs ->
  marked keep m p (header keep lin b) -> past keep m (S p) (body_inputs out b).
Proof.
  intros Graph Live Member Marks t Keep Need. exists p. split; [|lia].
  apply Marks; [exact Keep|]. apply (header_inputs _ _ _ _ _ _ _ Graph Live Member Keep).
  now left.
Qed.

Definition interval_block keep blocks lin across params first p b calls polls :=
  let m := touch_list_lo_hi p (initial_marks keep lin b params first) empty_points in
  let '(j, body, more) := scan_rinsts_points keep (S p) (rb_insts b) m calls in
  let at_jump := touch_list_lo_hi j (filter_keep_acc keep (rb_jump_uses b) []) body in
  let '(edges, flags) :=
    mark_poll_succs keep blocks lin (rb_idx b) (rb_succs b) (S j) at_jump polls in
  let final := touch_list_lo_hi (S (S (S j))) (nset_at (rb_idx b) across) edges in
  (next j, final, more, flags).


Theorem block_spec keep bs lin out across params first p b calls polls :
  rblocks_wf bs -> rblock_liveness keep bs = Some (lin,out,across) -> In b bs ->
  pts_wf 0 params ->
  let '(_, final, more, flags) :=
    interval_block keep (blocks_of bs) lin across params first p b calls polls in
  ordered final /\ incl calls more /\ preserves_flags polls flags /\
  block_marks keep (blocks_of bs) lin out b p final more flags /\
  (first = true -> forall t, In t params -> covers final t p).
Proof.
  intros Graph Live Member Sorted.
  pose proof (liveness_solved _ _ _ _ _ (proj1 Graph) Live) as Solved.
  destruct (start_block keep _ b params first p (sorted_in _ _ _ _ _ Solved) Sorted)
    as (Ready & Header & Args).
  unfold interval_block.
  pose proof (scan_spec keep (S p) (rb_insts b) _ calls Ready) as Body.
  destruct (scan_rinsts_points _ _ _ _ _) as [[j body] more].
  destruct Body as (-> & Good & Grow & Calls & Scan).
  set (j := jump_point (S p) (rb_insts b)).
  destruct (mark_kept keep body j (rb_jump_uses b) Good) as (AtJump & Jump & Uses).
  pose proof (outgoing_marks keep (blocks_of bs) lin (rb_idx b) (rb_succs b)
    (S j) _ polls AtJump) as Edges.
  destruct (mark_poll_succs _ _ _ _ _ _ _ _) as [edges flags].
  destruct Edges as (AtEdges & Edge & Polls & Flags & Sources).
  destruct (list_marks (S (S (S j))) (nset_at (rb_idx b) across) _ AtEdges)
    as (Ordered & Exit & Beyond).
  pose proof (extends_trans _ _ _ Edge Exit) as FromJump.
  pose proof (extends_trans _ _ _ Jump FromJump) as FromBody.
  pose proof (extends_trans _ _ _ Grow FromBody) as FromStart.
  pose proof (marked_incl _ _ _ _ _ FromStart Header) as Inputs.
  pose proof (extend_scan _ _ _ _ _ _ _ FromBody (incl_refl _) Scan) as Steps.
  pose proof (header_past _ _ _ _ _ _ _ _ Graph Live Member Inputs) as Early.
  pose proof (prior_at_jump _ _ _ _ _ (jump_inputs out b) Steps Early) as Past.
  pose proof (later_at_jump _ _ _ _ _ _ _ _ Solved Member
    (marked_incl _ _ _ _ _ FromJump Uses) (fun t H => Exit t _ (Sources t H)) Beyond) as Late.
  split; [exact Ordered|]. split; [exact Calls|]. split; [exact Polls|]. split.
  - constructor; [exact Inputs|exact Steps| |exact Flags].
    exact (covers_lifetime _ _ j j j _ ltac:(lia) Past Late).
  - intros First t Here. apply FromStart. now apply Args.
Qed.
