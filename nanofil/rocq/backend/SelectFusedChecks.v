(** A fused branch reads both operands but never stores the comparison
    result. We recover the operands from the plan before selection and
    locate the missing definition in the original block. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Asm Plan Fuse Abi Layout Emit EmitOps EmitInst Regs
  Amd64Survives Amd64StaticUsesLines Amd64EmitAllocation Amd64Lowering
  Located LocatedAllocation SelectLayout SelectWindows SelectDriver SelectFused
  SelectOperands SelectJumpRead.
From Backend Require Amd64AllocatedDefs Amd64FullCheck LocatedBindings LocatedAbi SelectBranchChecks SelectJumpInput.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The same test that removes the comparison checks its width and
    counts the branch as the only read of its result. *)
Lemma shape reads pb c k x y t u : eb_jump (build_eblock reads pb) = EJumpCmp c k x y t u ->
  (k = W \/ k = L) /\ exists d i, name_reads d reads = 1 /\
    pb_jump pb = PJump (JBranch (Tmp d) t u) /\
    build_einsts_rev reads 0 (pb_insts pb) [] =
      EPlain i (PInst (FPlain (Let d W (Cmp c k) [x;y]))) :: rev (eb_insts (build_eblock reads pb)).
Proof.
  unfold build_eblock. generalize (build_einsts_rev reads 0 (pb_insts pb) []).
  generalize (pb_jump pb). intros jump back J.
  repeat match type of J with
  | eb_jump (if ?a && ?b then _ else _) = _ => destruct (a && b) eqn:?
  | eb_jump (match ?v with _ => _ end) = _ => destruct v
  end; try discriminate; injection J as <- <- <- <- <- <-.
  all: repeat match goal with
  | H : _ && _ = true |- _ => apply andb_true_iff in H as [? ?]
  | H : name_eqb _ _ = true |- _ => apply term_eqb_eq in H; subst
  | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
  end; cbn [eb_insts]; unfold rev'; rewrite <- rev_alt, rev_involutive;
    split; [match goal with H : (match ?k with _ => _ end) = true |- _ => destruct k; discriminate || auto end|eauto 8].
Qed.

(** The removed comparison still pays for a read in the plan. If
    selection also removed the operand's definition, the plan would
    have to pay for a second read despite the single-use test. *)
Definition paid pl n :=
  (exists pb op, In pb (pl_blocks pl) /\ In (PInst (FPlain op)) (pb_insts pb) /\ In n (inst_uses op)) /\
  (In n (flat_map before_defs (pl_blocks pl)) -> In n (flat_map after_defs (allocated_blocks pl))).

Lemma charge pl pb n : let reads := plan_read_counts_acc (pl_blocks pl) nm_empty in
  In pb (pl_blocks pl) ->
  (forall m, hidden n reads (before_defs pb) (after_defs (build_eblock reads pb))
      (name_reads n (plan_read_counts_acc [pb] m) - name_reads n m) 1) ->
  In n (flat_map before_defs (pl_blocks pl)) -> In n (flat_map after_defs (allocated_blocks pl)).
Proof.
    intros reads P Local. rewrite allocated_blocks_map. fold reads.
    assert (Bound : forall bs m, In pb bs -> hidden n reads (flat_map before_defs bs)
      (flat_map after_defs (map (build_eblock reads) bs))
      (name_reads n (plan_read_counts_acc bs m) - name_reads n m) 1).
    { induction bs as [|a bs IH]; intros m I; [contradiction|].
      destruct I as [<-|I].
      - destruct (Local m) as [A G].
        destruct (SelectOperands.plan_bound n reads bs (plan_read_counts_acc [a] m)) as [S K].
        assert (Pos : forall es, 0 <= fold_right Z.add 0 (map (retained n) es)).
        { induction es; cbn [fold_right map]; [lia|]. unfold retained. pose proof (total_nonnegative n plain_uses (eb_insts a0)). unfold retained in *. lia. }
        specialize (Pos (map (build_eblock reads) bs)).
        unfold hidden. cbn [plan_read_counts_acc map flat_map] in *. rewrite !in_app_iff.
        split; [lia|]. intros [D|D]; [destruct (G D)|destruct (K D)]; intuition lia.
      - destruct (block_bound n reads a m) as (_ & A & G). destruct (IH (plan_read_counts_acc [a] m) I) as [S K].
        pose proof (total_nonnegative n plain_uses (eb_insts (build_eblock reads a))).
        unfold retained in A,G. unfold hidden. cbn [plan_read_counts_acc map flat_map] in *.
        rewrite !in_app_iff. split; [lia|]. intros [D|D]; [destruct (G D)|destruct (K D)]; intuition lia. }
    intro D. destruct (proj2 (Bound _ nm_empty P) D) as [Keep|[One Extra]]; [exact Keep|].
    change (name_reads n nm_empty) with 0 in Extra. fold reads in Extra. lia.
Qed.

Lemma kept pl eb c k x y t u n : In eb (allocated_blocks pl) -> eb_jump eb = EJumpCmp c k x y t u ->
  In n (value_temps [x;y]) -> paid pl n.
Proof.
  rewrite allocated_blocks_map. set (reads := plan_read_counts_acc (pl_blocks pl) nm_empty).
  intros B J Use. apply in_map_iff in B as (pb & <- & P).
  destruct (shape _ _ _ _ _ _ _ _ J) as (_ & d & i & Once & Jump & Body).
  destruct (expanded n reads (pb_insts pb) 0 []) as (es & Run & Back & Size & Gone).
  rewrite app_nil_r,Body in Run. subst es. split.
  - exists pb,(Let d W (Cmp c k) [x;y]). split; [exact P|]. split; [apply (Back i); now left|exact Use].
  - apply (charge pl pb n P). fold reads. intro m. pose proof (phi_count n (pb_phis pb) m).
    pose proof (inst_count n (pb_insts pb) (count_phis_reads (pb_phis pb) m)).
    pose proof (bumps n (pjump_uses (pb_jump pb)) (count_pinsts_reads (pb_insts pb) (count_phis_reads (pb_phis pb) m))) as Pay.
    rewrite Jump in Pay. pose proof (cost_nonnegative n (pjump_uses (PJump (JBranch (Tmp d) t u)))).
    pose proof (total_nonnegative n plain_uses (rev (eb_insts (build_eblock reads pb)))).
    cbn [total plain_uses pinst_uses finst_uses inst_uses] in Size,Gone.
    rewrite (cost_use n _ Use) in Size,Gone. cbn [plan_read_counts_acc]. rewrite Jump. split; [lia|].
    intro D. destruct (Gone D) as [[Eq|I]|Lost]; [|left|right; lia].
    + cbn in Eq. subst d. right. rewrite cost_use in Pay by now left. split; lia.
    + apply in_flat_map in I as (e & I & R). apply in_flat_map. exists e. now rewrite in_rev.
Qed.

(** ## The comparison has no machine home

    We account for each definition that survives in the selected
    prefix. The result occurs after that prefix, and [[ssa]] rules
    out a second definition anywhere else in the function. *)
Lemma access st i q p a : proven_access st i q p = Some a -> access_defs a = inst_temp_defs i.
Proof.
  unfold proven_access. intro E. repeat match type of E with
  | (match ?v with _ => _ end) = _ => destruct v
  end; try discriminate; injection E as <-; reflexivity.
Qed.

Lemma fused_names xs fi : fusion xs fi -> incl (finst_defs fi) (flat_map inst_temp_defs xs).
Proof.
  intros [single pr i rest f take Step]. unfold fused_step in Step.
  match type of Step with (match ?v with _ => _ end) = _ => destruct v as [[[q off] p]|] end.
  - destruct (_ && _) in Step; [|discriminate].
    destruct (proven_access _ _ _ _) eqn:E in Step; [|discriminate]. injection Step as <- <-.
    cbn [finst_defs flat_map]. rewrite (access _ _ _ _ _ E). apply incl_appl, incl_refl.
  - unfold fused_inst in Step. repeat match type of Step with
    | (match proven_access ?st ?j ?q ?p with _ => _ end) = _ => destruct (proven_access st j q p) eqn:E
    | (match ?v with _ => _ end) = _ => destruct v
    end; try discriminate; injection Step as <- <-; cbn [finst_defs firstn flat_map];
      try rewrite (access _ _ _ _ _ E); rewrite ?app_nil_r; first [apply incl_refl|apply incl_appr, incl_refl].
Qed.

Definition names xs := map fst (flat_map inst_temp_defs xs).

Lemma planned_names xs p : planned xs p -> incl (pinst_defs p) (names xs).
Proof.
  intros (fi & sy & payload & reads & F & L). apply incl_tran with (map fst (finst_defs fi)).
  2: apply incl_map, fused_names, F.
  destruct fi as [i| | |]; try solve [injection L as <-; apply incl_refl].
  2: rewrite (proj1 (LocatedAbi.dispatch_preserves _ _ _ _ _ _ _ L)); apply incl_refl.
  destruct i as [d k o args| | | |r v args| | | | | |]; try solve [injection L as <-; apply incl_refl].
  2: destruct v; try solve [injection L as <-; apply incl_refl];
     rewrite (proj1 (LocatedAbi.direct_preserves _ _ _ _ _ _ _ L)); apply incl_refl.
  unfold lower_inst in L. repeat match type of L with
  | (match ?v with _ => _ end) = _ => destruct v
  end; try discriminate; injection L as <-; apply incl_refl || apply incl_nil_l.
Qed.

Lemma prepared_names xs : names (prepared_insts xs) = names xs.
Proof.
  unfold names,prepared_insts. f_equal. induction xs as [|i xs IH]; [reflexivity|].
  cbn [flat_map]. rewrite flat_map_app,IH.
  destruct (Amd64FullCheck.prepared_cases i) as [Same|(q & lo & hi & r & al & args & Full & Kind)].
  - destruct i; cbn [flat_map]; now rewrite ?Same, ?app_nil_r.
  - destruct Kind; reflexivity.
Qed.

Lemma prefix pl b eb gs : aligned pl b eb gs -> incl (after_defs eb) (names (flat_map source gs)).
Proof.
  intros (_ & _ & _ & Code & _ & _ & Groups). unfold after_defs. rewrite Code, <- prepared_names.
  pose proof (intervals_cover gs Groups) as Cover. clear -Cover.
  induction Cover as [|xs e rest es Pick More IH]; [apply incl_refl|].
  unfold names. cbn [flat_map]. rewrite flat_map_app,map_app. apply incl_app; [apply incl_appl|now apply incl_appr].
  destruct Pick as [xs i p P|xs ys reads i p q e P Q Fuse]; [now apply planned_names|].
  rewrite flat_map_app,map_app. apply incl_appr. apply incl_tran with (pinst_defs q); [|now apply planned_names].
  unfold try_fuse_flight in Fuse. repeat match type of Fuse with
  | (match ?v with _ => _ end) = _ => destruct v
  end; try discriminate; injection Fuse as <-; apply incl_refl.
Qed.

Definition original b := map phi_dest (b_phis b) ++ flat_map inst_temp_defs (b_insts b).
Definition written eb := map (fun ph => match ph with Phi d _ _ => d end) (eb_phis eb) ++ after_defs eb.

Lemma phis ps : map fst (map phi_dest ps) = map (fun ph => match ph with Phi d _ _ => d end) ps.
Proof. rewrite map_map. apply map_ext. now intros []. Qed.

Lemma other_blocks pl bs es : Forall2 (fun b eb => exists gs, aligned pl b eb gs) bs es ->
  incl (flat_map written es) (map fst (flat_map original bs)).
Proof.
  induction 1 as [|b eb bs es [gs A] Tail IH]; [apply incl_refl|].
  pose proof (prefix _ _ _ _ A) as P. destruct A as (_ & Ph & Src & _).
  cbn [flat_map]. unfold original at 1. unfold written at 1. rewrite Ph,Src,flat_map_app,!map_app,phis.
  apply incl_app; [apply incl_appl|now apply incl_appr].
  apply incl_app; [apply incl_appl, incl_refl|now apply incl_appr, incl_appl].
Qed.

Lemma missing md sy f pl n eb : valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl -> nth_error (allocated_blocks pl) n = Some eb ->
  exists b gs, nth_error (fn_blocks f) n = Some b /\ aligned pl b eb gs /\
    (forall d h o args, (h = W \/ h = L) -> In (Let d h o args) (prepared_insts (residual b gs)) ->
      In (Let d h o args) (b_insts b) /\ ~ In d (materialized f (allocated_blocks pl))).
Proof.
  intros V M Low B. pose proof (lower_aligned _ _ _ Low) as A. unfold aligned_function in A.
  destruct (nth_error_split _ _ B) as (pre & post & E & <-). rewrite E in A.
  apply Forall2_app_inv_r in A as (bs & tail & Left & Rest & Src).
  inversion Rest as [|b e more es [gs Al] Right]; subst.
  exists b,gs. split.
  - rewrite Src, <- (Forall2_length Left),nth_error_app2,Nat.sub_diag; auto.
  - split; [exact Al|]. intros d h o args Width InTail.
    pose proof (prefix _ _ _ _ Al) as P. destruct Al as (_ & Ph & Body & _). split.
    + rewrite Body. apply in_or_app. right.
      apply in_flat_map in InTail as (raw & I & R).
      assert (Eq : prepared_check raw = Let d h o args) by
        (destruct raw; try contradiction; destruct R as [Eq|[]]; exact Eq).
      destruct (Amd64FullCheck.prepared_cases raw) as [Same|(q & lo & hi & r & al & vs & Full & _)]; [now rewrite <- Eq, Same|destruct Width; congruence].
    + pose proof (valid_function_temps _ _ V M) as Unique.
      change (NoDup (map fst (map (fun p => (snd p,fst p)) (body_params f) ++ flat_map original (fn_blocks f)))) in Unique.
      rewrite Src,flat_map_app in Unique. cbn [flat_map] in Unique. unfold original at 2 in Unique.
      rewrite Ph,Body,flat_map_app,!map_app,phis,map_map in Unique.
      assert (Last : In d (names (residual b gs))).
      { rewrite <- prepared_names. apply in_map_iff. exists (d,h). split; [reflexivity|].
        apply in_flat_map. eexists. split; [exact InTail|now left]. }
      unfold names in Last. apply in_split in Last as (l & r & Last).
      rewrite Last, <- !app_assoc in Unique. cbn [app] in Unique.
      repeat rewrite app_assoc in Unique. apply NoDup_remove_2 in Unique.
      rewrite E. change (~ In d (map snd (body_params f) ++ flat_map written (pre ++ eb :: post))).
      rewrite flat_map_app. cbn [flat_map]. unfold written at 2.
      pose proof (other_blocks _ _ _ Left d). pose proof (other_blocks _ _ _ Right d).
      specialize (P d). unfold names in P. cbn beta in Unique. rewrite !in_app_iff in Unique. rewrite !in_app_iff. tauto.
Qed.

(** ## The operands and emitted calls

    The ABI can drop an unused limit before selection counts reads.
    We therefore trace the comparison back through ABI lowering as
    well. A temporary in either position was already read there. *)
From Backend Require Import SelectFamilies.

(** A plan may expand a call into several actions. We only need to
    know that the original instruction read the same temporary. *)
Lemma material_plan sy f pl n h src p : lower_function sy f = Some pl ->
  In src (pl_blocks pl) -> In p (pb_insts src) ->
  (forall payload reads fi, lower_inst sy payload reads fi = Some p -> In n (finst_uses fi)) ->
  (In n (flat_map before_defs (pl_blocks pl)) -> In n (flat_map after_defs (allocated_blocks pl))) ->
  In (n,h) (function_temps f) -> proof_class h = false -> In n (materialized f (allocated_blocks pl)).
Proof.
  intros Plan Block Op Use Keep Def Class.
  assert (Origin : exists fs payload, fused_blocks (fn_params f) (fn_blocks f) = Some fs /\
    all_some (lower_block sy payload (fn_ret f) (pl_return pl) (auxiliary_reads fs)) fs = Some (pl_blocks pl)).
  { unfold lower_function in Plan. repeat match type of Plan with
    | (match ?v with _ => _ end) = _ => destruct v eqn:?
    end; try discriminate. injection Plan as <-. cbn [pl_blocks pl_return]. eauto. }
  destruct Origin as (fs & payload & Fuse & All).
  assert (Read : In n (flat_map fused_reads fs)).
  { destruct (all_some_out _ _ _ _ All Block) as (fb & Member & Lower).
    unfold lower_block in Lower. destruct (all_some _ _) as [pis|] eqn:Run in Lower; [|discriminate].
    injection Lower as <-. destruct (all_some_out _ _ _ _ Run Op) as (fi & Here & Step).
    apply in_flat_map. exists fb. split; [exact Member|]. unfold fused_reads.
    apply in_or_app. right. apply in_or_app. right. apply in_flat_map.
    exists fi. split; [exact Here|exact (Use _ _ _ Step)]. }
  assert (Value : In (n,h) (Amd64AllocatedDefs.values_of (Amd64AllocatedDefs.original_temps (body_params f) (fn_blocks f)))).
  { apply filter_In. split; [exact Def|]. cbn [snd]. now rewrite Class. }
  rewrite (Amd64AllocatedDefs.fused_results_preserved _ _ _ _ Fuse) in Value.
  apply filter_In in Value as [Value _]. apply in_app_iff in Value as [Param|Body]; apply in_or_app.
  - left. apply in_map_iff in Param as ([a v] & Eq & H). injection Eq as <- <-. apply in_map_iff. now exists (a,v).
  - right. apply in_flat_map in Body as (fb & Here & D).
    destruct (all_some_in _ _ _ _ All Here) as (pb & Lower & P).
    unfold lower_block in Lower. destruct (all_some _ _) as [pis|] eqn:Run in Lower; [|discriminate].
    injection Lower as <-. apply in_app_iff in D as [Phi|Result].
    + apply in_flat_map. rewrite allocated_blocks_map. apply in_map with (f:=build_eblock (plan_read_counts_acc (pl_blocks pl) nm_empty)) in P.
      eexists. split; [exact P|]. apply in_or_app. left. rewrite (proj2 (selected_header _ _)).
      apply in_map_iff in Phi as ([r a ps] & Eq & H). injection Eq as <- <-. apply in_map_iff. now exists (Syntax.Phi r a ps).
    + apply in_flat_map in Result as (fi & I & R). destruct (all_some_in _ _ _ _ Run I) as (pi & L & H).
      assert (Survives : In n (flat_map after_defs (allocated_blocks pl))).
      { apply Keep. apply in_flat_map. eexists. split; [exact P|]. apply in_flat_map. exists pi. split; [exact H|].
        eapply SelectJumpRead.result; [exact Here|exact I|exact L|exact Read|]. apply in_map_iff. now exists (n,h). }
      apply in_flat_map in Survives as (e & E & D). apply in_flat_map. exists e. split; [exact E|]. apply in_or_app. now right.
Qed.

(** A fused access and a plain instruction both retain the reads of
    the instruction that the ABI pass put in the plan. *)
Lemma material_input sy f pl n h src action : lower_function sy f = Some pl ->
  In src (pl_blocks pl) -> In (PInst action) (pb_insts src) -> In n (finst_uses action) ->
  (In n (flat_map before_defs (pl_blocks pl)) -> In n (flat_map after_defs (allocated_blocks pl))) ->
  In (n,h) (function_temps f) -> proof_class h = false -> In n (materialized f (allocated_blocks pl)).
Proof.
  intros Plan Block Op Use. apply (material_plan _ _ _ _ _ _ _ Plan Block Op).
  intros payload reads fi Step. unfold lower_inst in Step. repeat match type of Step with
  | (match ?v with _ => _ end) = _ => destruct v
  end; try discriminate; injection Step as <-; exact Use.
Qed.

Lemma material sy f pl n h : lower_function sy f = Some pl -> paid pl n ->
  In (n,h) (function_temps f) -> proof_class h = false -> In n (materialized f (allocated_blocks pl)).
Proof.
  intros Plan [(src & action & Block & Op & Use) Keep].
  exact (material_input _ _ _ _ _ _ _ Plan Block Op Use Keep).
Qed.

Local Definition safe := uninterrupted SelectExternal.runtime_name.

Lemma load rc v h r : forallb safe (rload rc v h r) = true.
Proof.
  destruct v; unfold rload; destruct (class_half h); try reflexivity.
  - destruct (nm_find _ _); [reflexivity|]. unfold with_slot. destruct (slot _ _); reflexivity.
  - unfold load_const_reg. repeat match goal with |- context [if ?v then _ else _] => destruct v end; reflexivity.
Qed.

Lemma compare rc half r y : forallb safe (rcompare_with_reg rc half r y) = true.
Proof.
  unfold rcompare_with_reg. destruct (direct_src_operand _ _ _); [reflexivity|]. now rewrite forallb_app,load.
Qed.

Lemma arms rc eb c t u next : forallb safe (rselected_branch rc c t u (eb_label eb) next) = true.
Proof.
    unfold safe. pose proof (SelectBranchChecks.edge rc (eb_label eb) t "t") as T.
    pose proof (SelectBranchChecks.edge rc (eb_label eb) u "f") as U.
    unfold SelectBranchChecks.safe in T,U. unfold rselected_branch.
    remember (redge_moves rc (eb_label eb) t "t") as yes. remember (redge_moves rc (eb_label eb) u "f") as no.
    assert (Jump : forall cond label, forallb safe (jump_if cond label) = true) by (intros [] l; reflexivity).
    unfold safe in Jump. repeat match goal with |- context [if ?v then _ else _] => destruct v end;
      rewrite ?forallb_app, ?T, ?U, ?Jump; reflexivity.
Qed.

Lemma runtime i f pl rc n eb c k x y t u : eb_jump eb = EJumpCmp c k x y t u ->
  runtime_only (Item i f pl rc (Terminator n eb)) = true.
Proof.
  intro J. unfold runtime_only,allowed_calls,emitted. cbn [action context lowered]. rewrite J.
  cbn [rejump_lines]. fold safe. rewrite forallb_app,arms,andb_true_r.
  destruct k; try reflexivity; destruct x; cbn [rcompare_flags];
    try destruct (nm_find _ _); rewrite ?forallb_app,?load,compare; reflexivity.
Qed.

(** The index matters because the checker looks up the branch in the
    source block at that index. Membership alone would let it inspect
    an unrelated block. *)
Section Branch.
Context (md : Syntax.module) (sy : symbols) (i : nat) (f : func) (pl : plan) (rc : rctx)
  (n : nat) (eb : eblock) (c : cond) (k : class) (x y : value) (t u : target).
Let a := Item i f pl rc (Terminator n eb).
Hypothesis V : valid md = Some true.
Hypothesis M : In (IFunc f) md.
Hypothesis Low : lower_function sy f = Some pl.
Hypothesis C : allocated_context sy f pl = Some rc.
Hypothesis B : nth_error (allocated_blocks pl) n = Some eb.

Lemma operand v : (k = W \/ k = L) -> (forall r, v = Tmp r -> paid pl r) ->
  valid_use (temp_defs f) k v = true -> integer_source a k v = true.
Proof.
  intros Width Use Test. destruct v as [r|z|g]; [|reflexivity|discriminate].
  unfold valid_use in Test. destruct (lookup _ _) as [h|] eqn:E; [|discriminate].
  destruct (lookup_some_in _ _ _ _ E) as (q & Name & Def). apply name_eqb_true in Name. subst q.
  assert (Class : proof_class h = false) by (destruct Width as [->| ->]; destruct h; discriminate || reflexivity).
  pose proof (material _ _ _ r h Low (Use r eq_refl)
    (LocatedBindings.inventory_in _ _ Def) Class) as Kept.
  destruct (SelectJumpInput.home md sy a V M Low C _ _ Def Class Kept) as [Word _].
  destruct Width as [->| ->]; destruct h; try discriminate; unfold integer_source; rewrite Word; try reflexivity.
  apply orb_true_iff. now right.
Qed.

Lemma ghost b d h o args : In b (fn_blocks f) -> In (Let d h o args) (b_insts b) ->
  ~ In d (materialized f (allocated_blocks pl)) ->
  pm_home (placement_of a) d = HGhost d false /\ has_temp a d h = true.
Proof.
  intros Here I Gone. split.
  - assert (Absent : existsb (name_eqb d) (materialized f (allocated_blocks pl)) = false).
    { destruct (existsb _ _) eqn:H; [|reflexivity]. apply existsb_exists in H as (q & InQ & Eq).
      apply name_eqb_true in Eq. subst q. contradiction. }
    unfold placement_of. cbn [a fn lowered context allocated_placement pm_home].
    unfold temp_home,has_home. now rewrite Absent.
  - assert (D : In (d,h) (temp_defs f)).
    { apply in_or_app. right. apply in_flat_map. exists b. split; [exact Here|]. apply in_or_app. right.
      apply in_flat_map. eexists. split; [exact I|now left]. }
    apply existsb_exists. exists (d,h). split; [exact (LocatedBindings.inventory_in _ _ D)|].
    cbn [fst snd]. rewrite (proj2 (name_eqb_true _ _) eq_refl). destruct h; reflexivity.
Qed.

Lemma comparison b d : (k = W \/ k = L) -> nth_error (fn_blocks f) n = Some b ->
  b_jump b = JBranch (Tmp d) t u -> In (Let d W (Cmp c k) [x;y]) (b_insts b) ->
  ~ In d (materialized f (allocated_blocks pl)) -> (exists code, cond_code c = Some code) /\
  hidden_result (placement_of a) (fn_blocks f) n = true /\
  valid_use (temp_defs f) k x = true /\ valid_use (temp_defs f) k y = true /\
  Validate.mem (edge_label t) (labels f) = true /\ Validate.mem (edge_label u) (labels f) = true.
Proof.
  intros Width At Branch I Gone. pose proof (nth_error_In _ _ At) as Here.
  destruct (LocatedBindings.block_checks _ _ _ V M Here) as (_ & Inst & Jump).
  rewrite Branch in Jump. cbn [valid_jump] in Jump. rewrite !andb_true_iff in Jump. destruct Jump as [[_ T] U].
  pose proof (proj1 (forallb_forall _ _) Inst _ I) as Check.
  cbn [valid_inst valid_op op_arg_classes combine forallb fst snd] in Check.
  repeat rewrite andb_true_iff in Check. destruct Check as [[[Ok _] _] [_ [X [Y _]]]].
  split; [destruct Width as [->| ->]; destruct c; discriminate || now eexists|].
  split; [|auto]. destruct (ghost _ _ _ _ _ Here I Gone) as [Home Temp].
  unfold hidden_result. rewrite At,Branch,Home,(proj2 (name_eqb_true _ _) eq_refl). exact Temp.
Qed.

Hypothesis J : eb_jump eb = EJumpCmp c k x y t u.

Theorem checks : (k = W \/ k = L) /\ (exists code, cond_code c = Some code) /\
  hidden_result (placement_of a) (fn_blocks f) n = true /\
  integer_source a k x = true /\ integer_source a k y = true /\ runtime_only a = true /\
  Validate.mem (edge_label t) (labels f) = true /\ Validate.mem (edge_label u) (labels f) = true.
Proof.
  assert (Width : k = W \/ k = L).
  { pose proof (nth_error_In _ _ B) as Here. rewrite allocated_blocks_map in Here.
    apply in_map_iff in Here as (pb & Eq & _). rewrite <- Eq in J. exact (proj1 (shape _ _ _ _ _ _ _ _ J)). }
  destruct (missing _ _ _ _ _ _ V M Low B) as (b & gs & At & Al & Lost).
  destruct (compare_suffix _ _ _ _ _ _ _ _ _ _ Al J) as (d & Branch & End).
  destruct (Lost d W (Cmp c k) [x;y] (or_introl eq_refl) ltac:(rewrite End; now left)) as [I Gone].
  destruct (comparison _ _ Width At Branch I Gone) as (Code & Hidden & X & Y & Targets).
  split; [exact Width|]. split; [exact Code|]. split; [exact Hidden|].
  split; [apply (operand x Width); [|exact X]|].
  - intros r Eq. apply (kept _ _ _ _ _ _ _ _ r (nth_error_In _ _ B) J). rewrite Eq. now left.
  - split; [apply (operand y Width); [|exact Y]|exact (conj (runtime _ _ _ _ _ _ _ _ _ _ _ _ J) Targets)].
    intros r Eq. apply (kept _ _ _ _ _ _ _ _ r (nth_error_In _ _ B) J). rewrite Eq. apply in_or_app. right. now left.
Qed.

End Branch.
