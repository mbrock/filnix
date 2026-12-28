(** We turn the register validator's answer into local rules
    for emitting instructions and edges. A write can use a
    parameter's register after its last use. The rules tell
    the certificate producer exactly when it may keep a fact
    about that register. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Fuse Abi Layout Regs RegsProof Amd64Layout
  Amd64Lowering Amd64Survives Amd64AllocatedChoice Amd64AllocatedCollision
  Amd64EmitAllocation.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Parameters

    The incoming moves write all the parameters, including
    unused ones. The path theorem accounts for every mapped
    parameter even on a path that stops at the first jump. *)

Definition arbitrary_result ri :=
  mkInstExec (fun _ => repeat 0%Z (List.length (ri_defs ri)))
    (fun _ => 0%Z) (fun _ => 0%Z).

Lemma arbitrary_results ins : insts_exec_wf ins (map arbitrary_result ins).
Proof.
  induction ins as [|i ins IH]; [exact I|]. split; [|exact IH].
  intro xs. cbn [arbitrary_result ie_eval]. apply repeat_length.
Qed.

Definition inputs_separate params (rm : ZMap.t hreg) :=
  forall x y r, In x params -> In y params -> x <> y ->
    zmap_find_nat x rm = Some r -> zmap_find_nat y rm = Some r -> False.

Theorem register_inputs_separate cm params bs rm :
  rblocks_wf bs -> bs <> [] ->
  valid_alloc cm params bs rm = true -> inputs_separate params rm.
Proof.
  intros Wf Nonempty Pass.
  destruct bs as [|b bs]; [contradiction|].
  set (need := cfg_trace_need (b :: bs) O []).
  assert (Path : cfg_trace_valid (b :: bs) O [] (map arbitrary_result (rb_insts b)))
    by apply arbitrary_results.
  rewrite <- (register_inputs _ _ _ _ need) in Pass.
  destruct (valid_alloc_sound _ _ _ _ _ _ _ Wf Pass Path (numbered_slots _ _ _ _))
    as (Distinct & _).
  - intros t Missing Here. apply in_or_app. right. apply filter_In.
    split; [exact Here|]. unfold missing. now rewrite Missing.
  - intros x y r X Y Diff Rx Ry.
    eapply no_dup_hregs_inj; [exact Distinct| | |exact Diff|exact Rx|exact Ry].
    all: apply (proj2 (nset_of_list_spec _)), filter_keep_dom_iff;
      split; [apply in_or_app; now left|congruence].
Qed.

(** ## A block and its successors

    The producer reads the same live sets as the validator.
    A slot has no entry in these sets, so we always retain
    its fact here and prove slot separation independently. *)

Definition reg_sets rm bs := rblock_liveness (Some (rm_dom_map rm)) bs.

Definition at_header rm bs i :=
  match reg_sets rm bs with
  | Some (lin,_,_) => nset_at i lin
  | None => []
  end.

Definition at_exit rm bs i :=
  match reg_sets rm bs with
  | Some (_,lout,_) => nset_at i lout
  | None => []
  end.

Definition end_need rm bs rb := rb_jump_uses rb ++ at_exit rm bs (rb_idx rb).

Definition needs (rm : ZMap.t hreg) live t := zmap_find_nat t rm = None \/ In t live.

Definition separate_writes (rm : ZMap.t hreg) ins last :=
  forall before i after, ins = before ++ i :: after ->
  forall d t r, In d (ri_defs i) -> In t (insts_need after last) -> d <> t ->
    zmap_find_nat d rm = Some r -> zmap_find_nat t rm = Some r -> False.

Record block_rules rm bs rb : Prop := {
  live_header : forall t,
    needs rm (insts_need (rb_insts rb) (end_need rm bs rb)) t ->
    ~ In t (phi_defs_raw (rb_phis rb)) ->
    needs rm (at_header rm bs (rb_idx rb)) t;
  live_writes : separate_writes rm (rb_insts rb) (end_need rm bs rb);
  live_edge : forall next poll t,
    In next bs -> In (rb_idx next,poll) (rb_succs rb) ->
    needs rm (at_header rm bs (rb_idx next)) t ->
    needs rm (end_need rm bs rb) t;
  live_poll : forall next t r,
    In next bs -> In (rb_idx next,true) (rb_succs rb) ->
    needs rm (at_header rm bs (rb_idx next)) t ->
    zmap_find_nat t rm = Some r -> hreg_callee_saved r = true
}.


Local Lemma checked_suffix rm ins last finish live :
  pts_wf O finish -> mapped_incl rm last finish ->
  check_rinsts_rev rm (Some (rm_dom_map rm)) (rev' ins) finish = Some live ->
  mapped_incl rm (insts_need ins last) live.
Proof.
  intros Sorted Included Check.
  assert (Slots : insts_slot_ok rm Z.of_nat ins last).
  { clear Check. induction ins; [exact I|]. split.
    - intros d t _ _ Diff _ _ Eq. apply Diff. symmetry. now apply Nat2Z.inj.
    - now apply IHins. }
  destruct (check_rinsts_rev_sound _ _ _ _ _ _ _ (fun _ => 0%Z)
    (mkMach (fun _ => 0%Z) (fun _ => 0%Z)) Sorted Check (arbitrary_results _) Included Slots)
    as (_ & Need & _).
  exact Need.
Qed.

Local Lemma checked_writes rm ins last finish live :
  pts_wf O finish -> mapped_incl rm last finish ->
  check_rinsts_rev rm (Some (rm_dom_map rm)) (rev' ins) finish = Some live ->
  separate_writes rm ins last.
Proof.
  intros Sorted Included Check pre ri tail Eq d t r Def Later Diff D T.
  unfold rev' in Check. rewrite <- rev_alt, Eq, rev_app_distr in Check.
  cbn [rev] in Check. rewrite <- app_assoc in Check.
  destruct (check_rinsts_rev_app_some _ _ _ _ _ _ Check) as (mid & Tail & Head).
  rewrite rev_alt in Tail.
  assert (Present : In t mid).
  { eapply checked_suffix; [exact Sorted|exact Included|exact Tail|congruence|exact Later]. }
  cbn [app check_rinsts_rev] in Head.
  destruct (negb (no_dup_hregs _ _)) eqn:Unique in Head; [discriminate|].
  apply negb_false_iff in Unique.
  eapply no_dup_hregs_inj; [exact Unique| | |exact Diff|exact D|exact T].
  - apply Amd64Survives.union_keeps_uses, (proj2 (nset_of_list_spec _)), filter_keep_dom_iff.
    split; [exact Def|congruence].
  - now apply Amd64AllocatedCollision.union_keeps_live.
Qed.


Local Opaque rblock_liveness.

Theorem allocation_block_rules cm params bs rm rb :
  rblocks_wf bs -> valid_alloc cm params bs rm = true -> In rb bs ->
  block_rules rm bs rb.
Proof.
  intros [Indexed _] Pass Member.
  unfold valid_alloc in Pass.
  destruct (ZMap.elements rm) as [|head rest] eqn:Elements.
  - assert (Empty : forall t, zmap_find_nat t rm = None).
    { intro t. destruct (zmap_find_nat t rm) as [r|] eqn:Found; [|reflexivity].
      apply zmap_find_in_elements in Found. rewrite Elements in Found. contradiction. }
    constructor.
    + intros. left. apply Empty.
    + intros pre i tail At d t r Def Later Diff D T. now rewrite Empty in D.
    + intros. left. apply Empty.
    + intros next t r Block Edge Live Reg. now rewrite Empty in Reg.
  - destruct (negb (classes_eligible _ _)); [discriminate|].
    rewrite <- Elements in Pass. fold (rm_dom_map rm) in Pass.
    set (keep := Some (rm_dom_map rm)) in *.
    destruct (rblock_liveness keep bs) as [[[lin lout] across]|] eqn:Sets; [|discriminate].
    apply andb_true_iff in Pass as [_ All].
    destruct (rblock_liveness_sound _ _ _ _ _ Indexed Sets)
      as (InSorted & OutSorted & EdgeIn & PhiIn & Header).
    destruct (check_rblocks_in _ _ _ _ _ _ _ All Member) as (live & Polls & Check & _).
    specialize (Header _ _ _ Member Check) as [_ Start].
    set (jumps := nset_of_list (filter_keep_acc keep (rb_jump_uses rb) [])) in *.
    set (finish := nset_union (nset_at (rb_idx rb) lout) jumps) in *.
    assert (Sorted : pts_wf O finish).
    { apply nset_union_spec; [apply OutSorted|apply nset_of_list_spec]. }
    assert (SetsHere : reg_sets rm bs = Some (lin,lout,across)) by exact Sets.
    assert (Included : mapped_incl rm (end_need rm bs rb) finish).
    { intros t Mapped At. unfold end_need, at_exit in At. rewrite SetsHere in At.
      apply in_app_or in At as [Jump|Exit].
      - apply Amd64Survives.union_keeps_uses, (proj2 (nset_of_list_spec _)), filter_keep_dom_iff.
        now split.
      - now apply Amd64AllocatedCollision.union_keeps_live. }
    constructor.
    + intros t [Slot|Needed] NotPhi; [now left|].
      destruct (zmap_find_nat t rm) as [r|] eqn:Reg; [|now left].
      right. unfold at_header. rewrite SetsHere.
      assert (Mapped : zmap_find_nat t rm <> None) by congruence.
      destruct (Start t (checked_suffix _ _ _ _ _ Sorted Included Check t Mapped Needed))
        as [Phi|Before]; [|exact Before].
      apply (proj2 (rblock_phi_defs_spec _ _ _)) in Phi as [[]|[Def _]]. contradiction.
    + exact (checked_writes _ _ _ _ _ Sorted Included Check).
    + intros next poll t Next Edge [Slot|Live]; [now left|].
      right. unfold end_need, at_exit. unfold at_header in Live. rewrite SetsHere in Live |- *.
      apply in_or_app. right. exact (EdgeIn _ _ _ _ Member Edge Live).
    + intros next t r Next Edge [Slot|Live] Reg; [congruence|].
      unfold at_header in Live. rewrite SetsHere in Live.
      pose proof (build_rb_map_in _ _ (ZMap.empty rblock) _ Indexed Next) as Find.
      destruct (check_succs_polls_in _ _ _ _ _ _ _ _ Polls Edge Find) as [_ Saved].
      eapply all_callee_saved_spec; [exact (Saved eq_refl)| |exact Reg].
      now apply Amd64AllocatedCollision.union_keeps_live.
Qed.


(** ## Moving forwards through the instructions

    The validation pass visits instructions in reverse.
    The emitter visits them in order, so we expose a rule
    for the first instruction and pass the rest to its
    continuation. *)

Definition retain rm t live := missing rm t || existsb (Nat.eqb t) live.

Lemma retain_spec rm t live : retain rm t live = true <-> needs rm live t.
Proof.
  unfold retain, needs, missing. rewrite orb_true_iff, existsb_exists.
  destruct (zmap_find_nat t rm) as [r|]; [|intuition].
  split.
  - intros [Bad|(u & Use & Same)]; [discriminate|].
    apply Nat.eqb_eq in Same. subst u. now right.
  - intros [Bad|Use]; [discriminate|]. right. exists t. now rewrite Nat.eqb_refl.
Qed.

Definition protects (rm : ZMap.t hreg) t ri :=
  forall d r, In d (ri_defs ri) ->
    zmap_find_nat t rm = Some r -> zmap_find_nat d rm <> Some r.

Lemma instruction_rule rm t ri tail last :
  separate_writes rm (ri :: tail) last ->
  ~ In t (ri_defs ri) ->
  let before := retain rm t (insts_need (ri :: tail) last) in
  let after := retain rm t (insts_need tail last) in
  (In t (ri_uses ri) -> before = true) /\
  (after = true -> before = true /\ protects rm t ri) /\
  separate_writes rm tail last.
Proof.
  intros Writes Fresh before after. split.
  - intro Read. apply retain_spec. right. apply in_or_app. now left.
  - split.
    + intro Later. apply retain_spec in Later as [Slot|Use].
      * split; [apply retain_spec; now left|]. intros d r Def Reg. congruence.
      * split.
        -- apply retain_spec. right. apply in_or_app. right.
           apply live_without_list_in. now split.
        -- intros d r Def Reg Dest.
           eapply (Writes [] ri tail eq_refl d t r Def Use); [congruence|exact Dest|exact Reg].
    + intros pre i post Eq. apply (Writes (ri :: pre) i post). cbn [app]. now rewrite <- Eq.
Qed.

Lemma block_rule_at_entry rm bs rb t :
  block_rules rm bs rb -> ~ In t (phi_defs_raw (rb_phis rb)) ->
  retain rm t (insts_need (rb_insts rb) (end_need rm bs rb)) = true ->
  retain rm t (at_header rm bs (rb_idx rb)) = true.
Proof.
  intros Rules Fresh Here. apply retain_spec. apply (live_header _ _ _ Rules); [|exact Fresh].
  now apply retain_spec.
Qed.

Lemma block_rule_at_edge rm bs rb next poll t :
  block_rules rm bs rb -> In next bs -> In (rb_idx next,poll) (rb_succs rb) ->
  retain rm t (at_header rm bs (rb_idx next)) = true ->
  retain rm t (end_need rm bs rb) = true /\
  (poll = true -> forall r, zmap_find_nat t rm = Some r -> hreg_callee_saved r = true).
Proof.
  intros Rules Member Edge At. apply retain_spec in At. split.
  - apply retain_spec. exact (live_edge _ _ _ Rules next poll t Member Edge At).
  - intros -> r. exact (live_poll _ _ _ Rules next t r Member Edge At).
Qed.
