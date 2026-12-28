(** Before fusion, the backend replaces a [[renew|renewal]] with a full
    check of the current pointer. The check no longer reads the earlier
    [[proof]], but the register scan loses nothing because the allocator
    gives that proof a ghost home. *)

From Stdlib Require Import List Bool Permutation.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Asm Plan Fuse Abi Regs Located LocatedAllocation
  LocatedGraph LocatedScan LocatedStages Amd64FullCheck.
From Backend Require Amd64AllocatedClasses Amd64Lowering Amd64ProofPrefix Amd64EmitExpand.
Import ListNotations.
Local Open Scope list_scope.

(** The calling convention can insert a hidden parameter between the
    parameters and the local definitions. The validator reserves its
    name, so the extra entry cannot hide a proof. *)
Lemma proof_unplaced md f pl rc n r : valid md = Some true -> In (IFunc f) md ->
  (valid_use (temp_defs f) A (Tmp n) = true \/ valid_use (temp_defs f) F (Tmp n) = true) ->
  pm_home (allocated_placement f pl rc) n <> HReg r.
Proof.
  intros V Fn Use. cbn [valid_use] in Use.
  destruct (lookup n (temp_defs f)) as [k|] eqn:Found; [|destruct Use; discriminate].
  assert (Class : lookup n (function_temps f) = Some k).
  { unfold function_temps, body_params. destruct (variadic_func f); [|exact Found].
    destruct (lookup_some_in _ _ _ _ Found) as (x & Eq & Def).
    apply name_eqb_true in Eq. subst x.
    pose proof (Amd64AllocatedClasses.validated_name _ _ _ _ V Fn Def) as Allowed.
    unfold temp_defs in Found. rewrite map_app, <- app_assoc, lookup_app.
    rewrite lookup_app in Found. cbn [map app fst snd lookup].
    destruct (name_eqb n FrameSlots.va_snapshot) eqn:Same; [|exact Found].
    apply name_eqb_true in Same. subst n. discriminate. }
  cbn [allocated_placement pm_home]. unfold temp_home, has_home.
  rewrite Class. destruct k, Use; try discriminate; rewrite andb_false_r; discriminate.
Qed.

(** A guarded renewal and a limit check would discard an ordinary
    value. [retained_reads] rules out both cases. *)
Lemma prepared_reads md f pl rc reads i n r : valid md = Some true -> In (IFunc f) md ->
  valid_inst md (temp_defs f) i = true -> retained_reads reads i ->
  pm_home (allocated_placement f pl rc) n = HReg r -> uses i n -> uses (prepared_check i) n.
Proof.
  intros V Fn Typed Keep Reg Read.
  destruct (prepared_cases i) as [->|(q & lo & hi & rights & al & args & -> & Kind)]; [exact Read|].
  destruct Kind; [exact Read| | |exact (False_rect _ Keep)|exact (False_rect _ Keep)].
  all: apply andb_true_iff in Typed as [_ Args]; apply andb_true_iff in Args as [_ Uses];
    cbn [forallb combine fst snd] in Uses; apply andb_true_iff in Uses as [First Rest].
  - destruct Read as [<-|Ptr]; [|exact Ptr].
    exact (False_rect _ (proof_unplaced _ _ _ _ _ _ V Fn (or_introl First) Reg)).
  - apply andb_true_iff in Rest as [Second _].
    destruct Read as [<-|[<-|Ptr]]; [| |exact Ptr].
    + exact (False_rect _ (proof_unplaced _ _ _ _ _ _ V Fn (or_introl First) Reg)).
    + exact (False_rect _ (proof_unplaced _ _ _ _ _ _ V Fn (or_introl Second) Reg)).
Qed.

(** Preparation preserves the order of all results. At a discarded
    source location we reuse the same live set on both sides. *)
Theorem prepare_stage md : valid md = Some true -> no_dropped_reads md -> prepare_statement md.
Proof.
  intros V Retain f pl rc fs b (Fn & Lower & Context & Fused & Block).
  exists []. split.
  - rewrite app_nil_r, !flat_map_concat_map, !map_map.
    pose proof (Amd64EmitExpand.prepared_names (b_insts b)) as Names.
    rewrite !flat_map_concat_map in Names. symmetry. apply Permutation_refl' in Names. exact Names.
  - intros _ tm rm bs ins outs before after.
    assert (Sub : incl (b_insts b) (b_insts b)) by apply incl_refl.
    revert Sub. generalize (b_insts b) at 1 3 4.
    intros xs. revert before. induction xs as [|i xs IH]; intros before Sub Run; [exact Run|].
    assert (Tail : incl xs (b_insts b)) by (intros x X; apply Sub; now right).
    rewrite Amd64ProofPrefix.prepared_cons in Run.
    destruct (Amd64ProofPrefix.location i) eqn:Loc.
    + destruct i; try discriminate. exists before. split; [|exact (IH before Tail Run)].
      constructor.
      * intros n t N [[]|[Next _]]. exact Next.
      * intros n t N [[Call _]|[Call _]]; [discriminate|contradiction Call; reflexivity].
      * intros n t d u N D Next Old [].
    + destruct Run as (mid & Step & Rest). exists mid. split; [|exact (IH mid Tail Rest)].
      assert (Here : In i (b_insts b)) by (apply Sub; now left).
      assert (Reads : forall n t, placed_number (allocated_placement f pl rc) tm n t ->
        uses i n -> uses (prepared_check i) n).
      { intros n t [_ [r R]]. exact (prepared_reads _ _ _ _ _ _ _ _ V Fn
          (Amd64Lowering.validated_inst _ _ _ _ V Fn Block Here)
          (Retain _ _ _ _ _ _ Fn Lower Context Fused Block Here) R). }
      assert (Call : inst_call (prepared_check i) = inst_call i).
      { destruct (prepared_cases i) as [->|(q & lo & hi & rights & al & args & -> & Kind)];
          [reflexivity|destruct Kind; reflexivity]. }
      unfold Amd64ProofMaps.prepare_check in Step.
      unfold source_event, outputs_of in Step. rewrite Amd64EmitExpand.prepared_definitions, Call in Step.
      destruct Step as [Carry Save Pair]. constructor.
      * intros n t N [Read|Live]. apply (Carry _ _ N). left. exact (Reads _ _ N Read).
        apply (Carry _ _ N). now right.
      * intros n t N [[During Read]|Live]. apply (Save _ _ N). left. split; [exact During|exact (Reads _ _ N Read)].
        apply (Save _ _ N). now right.
      * exact Pair.
Qed.
