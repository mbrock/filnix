(** An operand that the validator knows can still have a ghost home
    if selection erased its definition. A plain jump pays for a read
    of its own. The compiler cannot also spend that read on a fusion
    that erases the definition, even in a different block. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Plan Fuse Abi EmitInst Regs Amd64Survives
  LocatedAllocation Amd64EmitAllocation Amd64Lowering SelectOperands.
From Backend Require Amd64AllocatedDefs Amd64FullCheckSemantics LocatedAbi LocatedBranch.
Import ListNotations.
Local Open Scope Z_scope.

Section Reads.
Variable n : name.
Definition jump_cost eb := match eb_jump eb with
  | EJumpPlain j => cost n (pjump_uses j)
  | _ => 0 end.

Lemma bound reads pb m : let eb := build_eblock reads pb in
  hidden n reads (before_defs pb) (after_defs eb)
    (name_reads n (plan_read_counts_acc [pb] m) - name_reads n m) (jump_cost eb).
Proof.
  intro eb. unfold jump_cost. destruct (eb_jump eb) as [j| |] eqn:J.
  2,3: destruct (block_bound n reads pb m) as (_ & Size & Gone);
    pose proof (total_nonnegative n plain_uses (eb_insts eb)); fold eb in Size,Gone;
    unfold retained in *; split; [lia|intro D; destruct (Gone D); intuition lia].
  pose proof (LocatedBranch.branch_choice reads pb) as Branch. fold eb in Branch. rewrite J in Branch.
  inversion Branch; subst j.
  destruct (expanded n reads (pb_insts pb) 0 []) as (xs & Run & _ & Size & Gone).
  rewrite app_nil_r in Run. assert (Body : xs = rev (eb_insts eb)) by congruence. rewrite Body in Size,Gone.
  pose proof (phi_count n (pb_phis pb) m).
  pose proof (inst_count n (pb_insts pb) (count_phis_reads (pb_phis pb) m)).
  pose proof (bumps n (pjump_uses (pb_jump pb)) (count_pinsts_reads (pb_insts pb) (count_phis_reads (pb_phis pb) m))).
  pose proof (total_nonnegative n plain_uses (rev (eb_insts eb))).
  cbn [plan_read_counts_acc]. split; [lia|]. intro D. destruct (Gone D) as [Kept|Lost]; [left|right; lia].
  apply in_flat_map in Kept as (e & I & Def). apply in_flat_map. exists e. now rewrite in_rev.
Qed.

Lemma retained_jump pl eb j : In eb (allocated_blocks pl) -> eb_jump eb = EJumpPlain j ->
  In n (pjump_uses j) -> In n (flat_map before_defs (pl_blocks pl)) ->
  In n (flat_map after_defs (allocated_blocks pl)).
Proof.
  intros B J U D. rewrite allocated_blocks_map in B |- *.
  set (reads := plan_read_counts_acc (pl_blocks pl) nm_empty) in *.
  assert (Size : forall bs m, hidden n reads (flat_map before_defs bs)
    (flat_map after_defs (map (build_eblock reads) bs))
    (name_reads n (plan_read_counts_acc bs m) - name_reads n m)
    (fold_right Z.add 0 (map jump_cost (map (build_eblock reads) bs)))).
  { induction bs as [|pb bs IH]; intro m; [split; [cbn; lia|intros []]|].
    destruct (IH (plan_read_counts_acc [pb] m)) as [S K]. destruct (bound reads pb m) as [A G].
    unfold hidden. cbn [plan_read_counts_acc map flat_map fold_right] in *.
    rewrite !in_app_iff. split; [lia|]. intros [I|I]; [destruct (G I)|destruct (K I)]; intuition lia. }
  destruct (proj2 (Size (pl_blocks pl) nm_empty) D) as [Kept|[One More]]; [exact Kept|].
  change (name_reads n nm_empty) with 0 in More. fold reads in More.
  assert (Read : jump_cost eb = 1) by (unfold jump_cost; rewrite J; now apply cost_use).
  remember (map (build_eblock reads) (pl_blocks pl)) as es. exfalso. clear -B Read More One.
  rename B into I, More into Small. assert (Pos : forall e, 0 <= jump_cost e).
  { intro e. unfold jump_cost. destruct (eb_jump e); [apply cost_nonnegative|lia|lia]. }
  assert (Sum : forall xs, 0 <= fold_right Z.add 0 (map jump_cost xs)).
  { induction xs; cbn; [lia|pose proof (Pos a); lia]. }
  induction es as [|a es IH]; [contradiction|]. cbn [map fold_right] in Small.
  destruct I as [->|I]; [pose proof (Sum es); lia|apply IH; [exact I|pose proof (Pos a); lia]].
Qed.
End Reads.

(** The ABI can drop a span test or a limit only if no block reads
    its result. Calls can expand to several actions, but their result
    channels still name each destination once. *)
Lemma result sy payload fs fb fi pi n : In fb fs -> In fi (fb_insts fb) ->
  lower_inst sy payload (auxiliary_reads fs) fi = Some pi -> In n (flat_map fused_reads fs) ->
  In n (map fst (finst_defs fi)) -> In n (pinst_defs pi).
Proof.
  intros B I L Read D.
  assert (Used : Amd64FullCheckSemantics.captured n fi -> nm_mem n (auxiliary_reads fs) = true).
  { intro H. now apply (Amd64FullCheckSemantics.auxiliary_reads_exact _ _ _ _ B I H). }
  destruct fi as [i| | |]; try solve [injection L as <-; exact D].
  2: destruct (LocatedAbi.dispatch_preserves _ _ _ _ _ _ _ L) as [Eq _]; now rewrite <- Eq.
  destruct i as [d k o args| | | |r callee args| | | | | |]; try solve [injection L as <-; exact D].
  2: destruct callee; try solve [injection L as <-; exact D];
    destruct (LocatedAbi.direct_preserves _ _ _ _ _ _ _ L) as [Eq _]; now rewrite <- Eq.
  destruct D as [Eq|[]]. cbn in Eq. subst n. unfold lower_inst in L.
  repeat match type of L with
  | (if nm_mem d _ then _ else _) = _ => rewrite (Used ltac:(constructor)) in L
  | (match ?v with _ => _ end) = _ => destruct v
  end; try discriminate; injection L as <-; now left.
Qed.

Theorem materialized_read sy f pl b eb j n k : lower_function sy f = Some pl ->
  In b (fn_blocks f) -> In n (jump_uses (b_jump b)) ->
  In eb (allocated_blocks pl) -> eb_jump eb = EJumpPlain j -> In n (pjump_uses j) ->
  In (n,k) (function_temps f) -> proof_class k = false -> In n (materialized f (allocated_blocks pl)).
Proof.
  intros Plan B Use Block J Read Def Class.
  assert (Origin : exists fs payload, fused_blocks (fn_params f) (fn_blocks f) = Some fs /\
    all_some (lower_block sy payload (fn_ret f) (pl_return pl) (auxiliary_reads fs)) fs = Some (pl_blocks pl)).
  { unfold lower_function in Plan. repeat match type of Plan with
    | (match ?v with _ => _ end) = _ => destruct v eqn:?
    end; try discriminate. injection Plan as <-. cbn [pl_blocks pl_return]. eauto. }
  destruct Origin as (fs & payload & Fuse & All).
  assert (Source : In n (flat_map fused_reads fs)).
  { unfold fused_blocks in Fuse. apply in_map with (f:=prepared_block) in B.
    destruct (all_some_in _ _ _ _ Fuse B) as (fb & Run & Here).
    destruct (fused_insts _ _ _ _) in Run; [|discriminate]. injection Run as <-.
    apply in_flat_map. eexists. split; [exact Here|]. apply in_or_app. now left. }
  assert (Value : In (n,k) (Amd64AllocatedDefs.values_of (Amd64AllocatedDefs.original_temps (body_params f) (fn_blocks f)))).
  { apply filter_In. split; [exact Def|]. cbn [snd]. now rewrite Class. }
  rewrite (Amd64AllocatedDefs.fused_results_preserved _ _ _ _ Fuse) in Value.
  apply filter_In in Value as [Value _]. apply in_app_iff in Value as [Param|Body]; apply in_or_app.
  - left. apply in_map_iff in Param as ([t x] & Eq & H). injection Eq as <- <-. apply in_map_iff. now exists (t,x).
  - right. apply in_flat_map in Body as (fb & Here & D).
    destruct (all_some_in _ _ _ _ All Here) as (pb & Lower & P).
    unfold lower_block in Lower. destruct (all_some _ _) as [pis|] eqn:Run in Lower; [|discriminate].
    injection Lower as <-. apply in_app_iff in D as [Phi|Result].
    + apply in_flat_map. rewrite allocated_blocks_map. apply in_map with (f:=build_eblock (plan_read_counts_acc (pl_blocks pl) nm_empty)) in P.
      eexists. split; [exact P|]. apply in_or_app. left. rewrite (proj2 (selected_header _ _)).
      apply in_map_iff in Phi as ([d t ps] & Eq & H). injection Eq as <- <-. apply in_map_iff. now exists (Syntax.Phi d t ps).
    + apply in_flat_map in Result as (fi & I & R). destruct (all_some_in _ _ _ _ Run I) as (p & L & Op).
      assert (Survives : In n (flat_map after_defs (allocated_blocks pl))).
      { apply (retained_jump _ _ _ _ Block J Read). apply in_flat_map. eexists. split; [exact P|].
        apply in_flat_map. exists p. split; [exact Op|]. eapply result; [exact Here|exact I|exact L|exact Source|].
        apply in_map_iff. now exists (n,k). }
      apply in_flat_map in Survives as (e & E & H). apply in_flat_map. exists e. split; [exact E|]. apply in_or_app. now right.
Qed.
