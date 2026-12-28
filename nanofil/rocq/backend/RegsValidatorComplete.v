(** A function must supply each value that is live
    at entry. Given this condition, the allocator's
    choices pass the executable validator, even when
    some candidates stay in stack slots. *)

From Stdlib Require Import List Bool ZArith Lia Sorting.Sorted.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Plan Regs RegsProof LivenessRounds LivenessSweep LivenessCells RegsLiveSets RegsLiveTotal RegsGenKill RegsLiveFixed RegsLivePaths
  RegsColorChoice RegsColorSafe RegsCandidates RegsIntervalPoints RegsIntervalScan RegsColorCheck RegsIntervalBody RegsIntervalEdges RegsIntervalBlock RegsIntervals RegsIntervalsCheck.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition supplied bs params :=
  forall t, required bs t 0 -> In t params.

Definition entry_check rm params lin bs :=
  match bs with
  | [] => true
  | b :: _ =>
      let ps := register_set rm params in
      match nset_sub (nset_at (rb_idx b) lin) ps with
      | [] => no_dup_hregs rm ps
      | _ => false
      end
  end.

Lemma retained_spec keep params t :
  In t (retained_params keep params) <-> kept keep t /\ In t params.
Proof.
  unfold retained_params. rewrite (proj2 (nset_of_list_spec _)). apply filter_selected.
Qed.

Lemma parameter_set rm params t :
  In t (register_set rm params) <-> in_assignment rm t /\ In t params.
Proof.
  change (In t (retained_params (domain rm) params) <-> in_assignment rm t /\ In t params).
  rewrite retained_spec. unfold domain. now rewrite in_assignment_spec.
Qed.

Lemma parameters_apart keep bs lin out params ivm calls polls rm cm :
  selected cm keep rm ->
  intervals_for keep bs lin out bs (retained_params keep params) true 0 ivm calls polls ->
  coloring ivm calls polls rm -> bs <> [] ->
  no_dup_hregs rm (register_set rm params) = true.
Proof.
  intros Selected Intervals Painted SomeBlock.
  apply no_collision; [exact (proj1 (nset_of_list_spec _))|].
  assert (Entry : forall t, In t (register_set rm params) -> occupies ivm t 0).
  { intros t Here. apply parameter_set in Here as [Assigned Here].
    apply (parameter_marks _ _ _ _ _ _ _ _ _ _ _ Intervals eq_refl SomeBlock).
    apply retained_spec. split; [exact (among_candidates _ _ _ Selected t Assigned)|exact Here]. }
  intros t u r T U R S. exact (exclusive _ _ _ _ Painted _ _ _ _ R S (Entry _ T) (Entry _ U)).
Qed.

Lemma entry_checked rm bs params lin out across :
  rblocks_wf bs -> supplied bs params ->
  rblock_liveness (domain rm) bs = Some (lin,out,across) ->
  (bs <> [] -> no_dup_hregs rm (register_set rm params) = true) ->
  entry_check rm params lin bs = true.
Proof.
  destruct bs as [|b rest]; [reflexivity|]. intros Graph Supply Actual Apart.
  pose proof (sorted_in _ _ _ _ _ (liveness_solved _ _ _ _ _ (proj1 Graph) Actual)
    (rb_idx b)) as Sorted.
  destruct (nset_sub_spec _ (register_set rm params) Sorted (proj1 (nset_of_list_spec _)))
    as [_ Diff].
  cbn [entry_check]. destruct (nset_sub _ _) as [|t ts] eqn:Extra; [apply Apart; discriminate|].
  destruct (proj1 (Diff t) (or_introl eq_refl)) as [Here Missing]. exfalso. apply Missing.
  apply (live_iff Graph Actual) in Here as [Assigned Need]. apply parameter_set.
  split; [now apply in_assignment_spec|]. apply Supply. now rewrite (proj1 (proj1 Graph)) in Need.
Qed.


(** ## Assembling the validation result

    The second liveness run has the same block
    budget as the first. Its domain contains exactly
    the temporaries that received registers. *)

Lemma assemble_validation cm params bs rm lin out across :
  classes_eligible (ZMap.elements rm) cm = true ->
  rblock_liveness (domain rm) bs = Some (lin,out,across) ->
  entry_check rm params lin bs = true ->
  check_rblocks rm (domain rm) (blocks_of bs) lin out bs = true ->
  valid_alloc cm params bs rm = true.
Proof.
  intros Classes Live Entry Blocks. unfold valid_alloc.
  destruct (ZMap.elements rm) as [|x xs] eqn:Rows; [reflexivity|].
  rewrite Classes. cbn [negb]. rewrite <- Rows. fold (rm_dom_map rm) (domain rm).
  rewrite Live. fold (blocks_of bs). rewrite Blocks, andb_true_r. exact Entry.
Qed.

Theorem validator_complete cm params bs keep lin out across ivm calls polls rm :
  rblocks_wf bs -> within_rounds bs -> supplied bs params ->
  rblock_liveness keep bs = Some (lin,out,across) ->
  computed_intervals keep bs lin across params = (ivm,calls,polls) ->
  selected cm keep rm -> coloring ivm calls polls rm ->
  valid_alloc cm params bs rm = true.
Proof.
  intros Graph Small Supply Live Built Selected Painted.
  pose proof (computed_intervals_spec _ _ _ _ _ _ _ _ _ Graph Live Built) as Intervals.
  destruct (rblock_liveness_total (domain rm) _ (proj1 Graph) Small)
    as (lin' & out' & across' & Actual).
  pose proof (parameters_apart _ _ _ _ _ _ _ _ _ _ Selected Intervals Painted) as Apart.
  apply (assemble_validation _ _ _ _ _ _ _ (checked_classes _ _ _ Selected) Actual).
  - exact (entry_checked _ _ _ _ _ _ Graph Supply Actual Apart).
  - exact (blocks_checked Graph Live Actual Selected Intervals Painted bs (incl_refl bs)).
Qed.


(** Both the weighting policy and the choice of
    partners for phi nodes are free to change the
    candidate order. The proof uses the properties
    of the chosen map and never enumerates orders. *)

Definition priorities bs :=
  compute_temp_weights bs
    (build_block_weights bs (collect_backedges bs) (ZMap.empty Z)) (ZMap.empty Z).

Theorem allocate_regs_total cm va params bs :
  rblocks_wf bs -> within_rounds bs -> natural_keys cm -> supplied bs params ->
  exists rm, allocate_regs cm va params bs = Some rm /\ valid_alloc cm params bs rm = true.
Proof.
  intros Graph Small Keys Supply.
  unfold allocate_regs. fold (priorities bs) (weighted cm va (priorities bs)).
  fold (pool cm va (priorities bs) candidate_cap).
  destruct (pool cm va (priorities bs) candidate_cap) as [km [|c cs]] eqn:Pool.
  - exists (ZMap.empty hreg). split; reflexivity.
  - pose proof (pool_valid _ _ _ _ _ _ Keys Pool) as Candidates.
    destruct (rblock_liveness_total (Some km) _ (proj1 Graph) Small)
      as (lin & out & across & Live).
    rewrite Live.
    fold (blocks_of bs) (retained_params (Some km) params).
    fold (computed_intervals (Some km) bs lin across params).
    destruct (computed_intervals _ _ _ _ _) as [[ivm calls] polls] eqn:Built.
    pose proof (computed_intervals_spec _ _ _ _ _ _ _ _ _ Graph Live Built) as Intervals.
    set (partners := collect_phi_partners bs (ZMap.empty (list nat))).
    pose proof (selected_map _ _ _ ivm calls polls partners Candidates) as Selected.
    pose proof (coloring_safe (c :: cs) _ _ polls partners
      (ranges_ordered _ _ _ _ _ _ _ _ _ _ _ Intervals)
      (calls_ordered _ _ _ _ _ _ _ _ _ _ _ Intervals)) as Painted.
    pose proof (validator_complete _ _ _ _ _ _ _ _ _ _ _ Graph Small Supply Live Built
      Selected Painted) as Pass.
    fold (chosen_registers (c :: cs) ivm calls polls partners).
    rewrite Pass. eexists. split; [reflexivity|exact Pass].
Qed.
