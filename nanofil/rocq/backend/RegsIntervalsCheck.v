(** The validator recomputes liveness after the
    allocator has decided which values get registers.
    We show that its smaller sets fit inside the
    ranges that the allocator used to color the
    larger sets. *)

From Stdlib Require Import List Bool ZArith Lia Sorting.Sorted.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Plan Regs RegsProof LivenessRounds LivenessSweep LivenessCells RegsLiveSets RegsLiveTotal RegsGenKill RegsLiveFixed RegsLivePaths
  RegsColorChoice RegsColorSafe RegsCandidates RegsIntervalPoints RegsIntervalScan RegsColorCheck RegsIntervalBody RegsIntervalEdges RegsIntervalBlock RegsIntervals.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Section Checking.
Context {bs : list rblock} {keep : option (ZMap.t unit)}
  {lin out across lin' out' across' : ZMap.t (list nat)}
  {cm : ZMap.t class} {rm : assignment} {params : list nat}
  {ivm : ranges} {calls : list nat} {polls : poll_map}.
Hypothesis Graph : rblocks_wf bs.
Hypothesis Live : rblock_liveness keep bs = Some (lin,out,across).
Hypothesis Actual : rblock_liveness (domain rm) bs = Some (lin',out',across').
Hypothesis Selected : selected cm keep rm.
Hypothesis Intervals :
  intervals_for keep bs lin out bs (retained_params keep params) true 0 ivm calls polls.
Hypothesis Painted : coloring ivm calls polls rm.

Lemma block_respects m : includes_marks ivm m -> respects keep m calls rm.
Proof.
  intro Included. constructor.
  - exact (among_candidates _ _ _ Selected).
  - intros t u r p R S T U. eapply (exclusive _ _ _ _ Painted _ _ r p);
      [exact R|exact S|now apply Included|now apply Included].
  - intros t r p R T Call. exact (saved_at_call _ _ _ _ Painted t r p R (Included t p T) Call).
Qed.


Lemma output_set b :
  In b bs ->
  represents rm (nset_at (rb_idx b) out') (nset_at (rb_idx b) out).
Proof.
  intro Member. split.
  - exact (sorted_out _ _ _ _ _ (liveness_solved _ _ _ _ _ (proj1 Graph) Actual) (rb_idx b)).
  - intros t Here. apply (out_iff Graph Actual _ _ Member) in Here as [Mapped Need].
    apply in_assignment_spec in Mapped. split; [exact Mapped|].
    apply (out_iff Graph Live _ _ Member).
    exact (conj (among_candidates _ _ _ Selected t Mapped) Need).
Qed.

Lemma header_set b :
  represents rm (header (domain rm) lin' b) (header keep lin b).
Proof.
  pose proof (sorted_in _ _ _ _ _ (liveness_solved _ _ _ _ _ (proj1 Graph) Actual)) as Good.
  pose proof (sorted_in _ _ _ _ _ (liveness_solved _ _ _ _ _ (proj1 Graph) Live)) as Sorted.
  destruct (header_spec (domain rm) lin' b Good) as [Valid Spec]. split; [exact Valid|].
  intros t Here. rewrite Spec, (live_iff Graph Actual) in Here.
  unfold domain in Here. rewrite in_assignment_spec in Here.
  destruct Here as [[Assigned Need]|[Assigned Phi]]; split; try exact Assigned;
    apply (proj2 (header_spec keep lin b Sorted) t).
  - left. apply (live_iff Graph Live). exact (conj (among_candidates _ _ _ Selected t Assigned) Need).
  - right. exact (conj (among_candidates _ _ _ Selected t Assigned) Phi).
Qed.

Lemma allocated_marks b :
  In b bs -> exists p m, block_marks keep (blocks_of bs) lin out b p m calls polls /\
    respects keep m calls rm.
Proof.
  intro Member.
  destruct (records_all _ _ _ _ _ _ _ _ _ _ _ Intervals _ Member)
    as (p & m & Marks & Included).
  exists p,m. split; [exact Marks|now apply block_respects].
Qed.

Lemma successors_checked b edges :
  In b bs -> incl edges (rb_succs b) ->
  flagged keep (blocks_of bs) lin (rb_succs b) polls ->
  check_succs_polls rm (domain rm) (blocks_of bs) lin' edges = true.
Proof.
  intros Member. induction edges as [|[j poll] edges IH]; intros Part Flags; [reflexivity|].
  assert (Edge : In (j,poll) (rb_succs b)) by (apply Part; now left).
  destruct (target_block _ _ _ _ Graph Member Edge) as (a & Target & <-).
  destruct (allocated_marks a Target) as (p & m & Marks & Respects).
  pose proof (marked_apart _ _ _ _ _ _ _ Respects (start_marks _ _ _ _ _ _ _ _ _ Marks)
    (header_set a)) as Separate.
  cbn [check_succs_polls]. fold (target_header (domain rm) (blocks_of bs) lin' (rb_idx a)).
  rewrite (header_at _ _ _ _ (proj1 Graph) Target), Separate.
  assert (Saved : poll = true -> all_callee_saved rm (header (domain rm) lin' a) = true).
  { intros ->. apply callee_check. intros t r Here Assignment.
    apply (saved_at_poll _ _ _ _ Painted _ _ Assignment). apply (Flags _ _ Edge).
    rewrite (header_at _ _ _ _ (proj1 Graph) Target).
    exact (proj2 (proj2 (header_set a) t Here)). }
  specialize (IH (fun x H => Part _ (or_intror H)) Flags).
  destruct poll; [rewrite (Saved eq_refl)|]; exact IH.
Qed.


(** ## Checking the body

    The jump tells the backward scan what it has
    to keep. On reaching the header the scan finds
    the live inputs and the values just assigned
    by phi nodes. *)

Definition validator_end b :=
  nset_union (nset_at (rb_idx b) out') (register_set rm (rb_jump_uses b)).

Lemma end_sets b :
  In b bs ->
  represents rm (nset_at (rb_idx b) out') (jump_inputs out b) /\
  represents rm (validator_end b) (jump_inputs out b).
Proof.
  intro Member. split.
  - eapply represents_incl; [exact (output_set b Member)|].
    intros t Here. apply in_or_app. now right.
  - eapply represents_incl.
    + exact (represents_union _ _ _ _ _ (output_set b Member)
        (registers_represent rm (rb_jump_uses b))).
    + intros t Here. unfold jump_inputs. rewrite in_app_iff in Here |- *. tauto.
Qed.

Lemma checked_inputs b xs :
  In b bs -> represents rm xs (body_inputs out b) ->
  represents rm (nset_union xs (rblock_phi_defs_acc (domain rm) (rb_phis b) []))
    (header keep lin b).
Proof.
  intros Member Sub.
  assert (Phis : represents rm (rblock_phi_defs_acc (domain rm) (rb_phis b) [])
    (phi_defs_raw (rb_phis b))).
  { split; [exact (proj1 (rblock_phi_defs_spec _ _ _))|].
    intros t Here. apply selected_phi_defs in Here as [Assigned Here].
    split; [now apply in_assignment_spec|exact Here]. }
  destruct (represents_union _ _ _ _ _ Sub Phis) as [Sorted Members].
  split; [exact Sorted|]. intros t Here. destruct (Members t Here) as [Mapped Need].
  split; [exact Mapped|]. apply (header_inputs _ _ _ _ _ _ _ Graph Live Member).
  - exact (among_candidates _ _ _ Selected t Mapped).
  - now apply in_app_iff in Need.
Qed.

Theorem blocks_checked todo :
  incl todo bs -> check_rblocks rm (domain rm) (blocks_of bs) lin' out' todo = true.
Proof.
  induction todo as [|b rest IH]; intro Part; [reflexivity|].
  assert (Member : In b bs) by (apply Part; now left).
  destruct (allocated_marks b Member) as (p & m & [Start Body Jump Flags] & Respects).
  destruct (end_sets b Member) as [Out End].
  pose proof (marked_apart _ _ _ _ _ _ _ Respects Jump Out) as OutSafe.
  pose proof (marked_apart _ _ _ _ _ _ _ Respects Jump End) as EndSafe.
  pose proof (successors_checked b _ Member (incl_refl _) Flags) as Edges.
  pose proof (header_past _ _ _ _ _ _ _ _ Graph Live Member Start) as Early.
  assert (Last : future keep m (jump_point (S p) (rb_insts b)) (jump_inputs out b)).
  { intros t Keep Here. eexists. split; [exact (Jump t Keep Here)|lia]. }
  destruct (scan_checked _ _ _ _ _ _ _ _ Respects Body Early Last End)
    as (input & Pass & Sub).
  pose proof (marked_apart _ _ _ _ _ _ _ Respects Start (checked_inputs b _ Member Sub)) as AtStart.
  cbn [check_rblocks]. fold (register_set rm (rb_jump_uses b)) (validator_end b).
  rewrite OutSafe, EndSafe, Edges, Pass, AtStart. apply IH.
  intros a Here. apply Part. now right.
Qed.
End Checking.
