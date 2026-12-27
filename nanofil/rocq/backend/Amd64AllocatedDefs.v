(** The register allocator numbers the [[temporary]] definitions
    in the original function, including those of checks.
    Fusion drops the [[proof]] that justified an access. We show
    that it keeps every definition of a value that needs storage. *)

From Stdlib Require Import ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Validate.
From Backend Require Import Plan Fuse Abi Regs Amd64AllocatedFrame.
From Backend Require Import Amd64FullCheck.
Import ListNotations.
Local Open Scope list_scope.

(** ## Which definitions survive fusion

    An access defines the same result whether it uses a fresh
    check or reuses one. A call through a checked pointer also
    defines its original results. *)

Local Lemma access_results st i q p a :
  proven_access st i q p = Some a -> access_defs a = inst_temp_defs i.
Proof.
  unfold proven_access. intro E.
  repeat match type of E with
  | (match ?v with _ => _ end) = _ => destruct v
  end; try discriminate; injection E as <-; reflexivity.
Qed.

Definition values_of (ds : list (name * class)) :=
  filter (fun d => negb (proof_class (snd d))) ds.

Definition first_defs (rest : list inst) (take : bool) :=
  match take, rest with
  | true, i :: _ => inst_temp_defs i
  | _, _ => []
  end.

Local Lemma fused_results i rest fi take :
  fused_inst i rest = Some (fi,take) ->
  values_of (inst_temp_defs i ++ first_defs rest take) = values_of (finst_defs fi).
Proof.
  unfold fused_inst. intro E.
  repeat match type of E with
  | (match proven_access ?st ?j ?q ?p with _ => _ end) = _ =>
      destruct (proven_access st j q p) eqn:Access
  | (match ?v with _ => _ end) = _ => destruct v
  end; try discriminate; injection E as <- <-; cbn [first_defs finst_defs];
    rewrite ?app_nil_r; try reflexivity.
  all: rewrite (access_results _ _ _ _ _ Access); reflexivity.
Qed.

Lemma fused_step_results single pr i rest fi take :
  fused_step single pr i rest = Some (fi,take) ->
  values_of (inst_temp_defs i ++ first_defs rest take) = values_of (finst_defs fi).
Proof.
  unfold fused_step. intro E.
  match type of E with
  | (match ?found with _ => _ end) = _ => destruct found as [[[q offset] p]|]
  end.
  - destruct (_ && _) in E; [|discriminate].
    destruct (proven_access Heap i q (AtValue p)) as [a|] eqn:Access; [|discriminate].
    injection E as <- <-. cbn [first_defs finst_defs].
    rewrite app_nil_r, (access_results _ _ _ _ _ Access). reflexivity.
  - now apply fused_results.
Qed.

Local Lemma values_append xs ys :
  values_of (xs ++ ys) = values_of xs ++ values_of ys.
Proof. apply filter_app. Qed.

(** When a check takes its access, the recursive call processes
    the tail beyond both instructions. Otherwise the tail starts
    just after the current instruction. *)
Local Lemma block_results single ins pr acc fis :
  fused_insts single ins pr acc = Some fis ->
  values_of (flat_map finst_defs (rev acc) ++ flat_map inst_temp_defs ins) =
  values_of (flat_map finst_defs fis).
Proof.
  remember (length ins) as fuel.
  assert (Bound : (length ins <= fuel)%nat) by lia. clear Heqfuel.
  revert ins pr acc fis Bound. induction fuel as [|fuel IH];
    intros [|i rest] pr acc fis Bound Done; [|cbn [length] in Bound; lia| |].
  1,2: cbn [fused_insts] in Done; injection Done as <-;
    unfold rev'; rewrite <- rev_alt; now rewrite app_nil_r.
  - cbn [fused_insts] in Done.
    destruct (fused_step _ _ _ _) as [[fi take]|] eqn:Step in Done; [|discriminate].
    pose proof (fused_step_results _ _ _ _ _ _ Step) as Defs.
    destruct take, rest as [|j rest]; cbn [fst snd] in Done;
      match type of Done with
      | fused_insts _ ?xs _ _ = _ =>
          assert (Short : (length xs <= fuel)%nat) by (cbn [length] in Bound |- *; lia)
      end; pose proof (IH _ _ _ _ Short Done) as Tail;
      cbn [rev] in Tail; rewrite flat_map_app, <- app_assoc in Tail;
      cbn [flat_map app] in Tail |- *; rewrite ?app_nil_r in Tail;
      cbn [first_defs] in Defs;
      rewrite !values_append in Tail; rewrite !values_append in Defs;
      rewrite !values_append;
      cbn [values_of filter] in Defs;
      rewrite <- Tail, <- Defs; rewrite ?app_nil_r, ?app_assoc; reflexivity.
Qed.

Local Lemma prepared_results ins :
  flat_map inst_temp_defs (prepared_insts ins) = flat_map inst_temp_defs ins.
Proof.
  induction ins as [|i rest IH]; [reflexivity|].
  unfold prepared_insts in *. cbn [flat_map]. rewrite flat_map_app, IH.
  destruct (prepared_cases i) as [Same|(q & lo & hi & r & al & args & Full & Kind)].
  - destruct i; cbn [flat_map]; now rewrite ?Same, ?app_nil_r.
  - destruct Kind; reflexivity.
Qed.

Definition original_temps ps bs :=
  map (fun p => (snd p, fst p)) ps ++
  flat_map (fun b => map phi_dest (b_phis b) ++ flat_map inst_temp_defs (b_insts b)) bs.

(** The two lists have exactly the same non-proof results, in
    definition order, including all parameters and phis. *)
Theorem fused_results_preserved ps body bs fs :
  fused_blocks ps bs = Some fs ->
  values_of (original_temps body bs) = values_of (frame_temps body fs).
Proof.
  unfold fused_blocks. generalize (single_proofs ps (map prepared_block bs)).
  intros single. unfold original_temps, frame_temps. rewrite !values_append.
  intro Done. f_equal.
  revert fs Done. induction bs as [|b bs IH]; intros fs Done.
  - injection Done as <-. reflexivity.
  - cbn [map all_some prepared_block b_insts] in Done.
    destruct (fused_insts _ _ _ _) as [fis|] eqn:Block in Done; [|discriminate].
    destruct (all_some _ _) as [tail|]; [|discriminate]. injection Done as <-.
    specialize (IH tail eq_refl).
    pose proof (block_results _ _ _ _ _ Block) as Defs.
    cbn [rev flat_map app] in Defs. rewrite prepared_results in Defs.
    cbn [flat_map fb_phis fb_insts prepared_block b_phis].
    now rewrite !values_append, IH, Defs.
Qed.

(** ## Reading the class table

    The allocator records the first definition of a name in its
    class table. Each entry points back to an actual definition
    and gives an index within the list of names. *)

Local Definition classified defs (st : nmap nat * ZMap.t class * list name * nat) :=
  let '(_,cm,names,count) := st in
  length names = count /\
  forall i k, zmap_find_nat i cm = Some k ->
    (i < count)%nat /\ exists n, nth_error (rev names) i = Some n /\ In (n,k) defs.

Local Lemma classified_add defs st n k :
  classified defs st -> In (n,k) defs -> classified defs (record_temp_def st n k).
Proof.
  destruct st as [[[tm cm] names] count]. unfold record_temp_def.
  destruct (nm_mem n tm); [auto|].
  intros [<- Lookup] Here. split; [reflexivity|]. intros i c.
  unfold zmap_find_nat, zmap_add_nat. cbn [rev].
  destruct (Nat.eq_dec i (length names)) as [->|Other].
  - rewrite ZF.add_eq_o by reflexivity. intro E. injection E as <-.
    split; [lia|]. exists n. split; [|exact Here].
    rewrite nth_error_app2, length_rev by (rewrite length_rev; lia).
    now rewrite Nat.sub_diag.
  - rewrite ZF.add_neq_o by lia. intro Old.
    destruct (Lookup i c Old) as [Bound [m [Index Def]]].
    split; [lia|]. exists m. split; [|exact Def].
    now rewrite nth_error_app1 by (rewrite length_rev; lia).
Qed.

Local Lemma classified_function f :
  classified (original_temps (body_params f) (fn_blocks f))
    (number_func_blocks (fn_blocks f)
      (number_params (body_params f) (nm_empty, ZMap.empty class, [], O))).
Proof.
  set (defs := original_temps (body_params f) (fn_blocks f)).
  assert (Params : forall ps st, classified defs st ->
    incl (map (fun p => (snd p,fst p)) ps) defs -> classified defs (number_params ps st)).
  { induction ps as [|[k d] ps IH]; intros st C Inc; [exact C|].
    apply incl_cons_inv in Inc as [Here Tail]. apply IH; [now apply classified_add|exact Tail]. }
  assert (Phis : forall ph st, classified defs st ->
    incl (map phi_dest ph) defs -> classified defs (number_phis ph st)).
  { induction ph as [|[d k ps] ph IH]; intros st C Inc; [exact C|].
    apply incl_cons_inv in Inc as [Here Tail]. apply IH; [now apply classified_add|exact Tail]. }
  assert (Defs : forall ds st, classified defs st ->
    incl ds defs -> classified defs (number_inst_defs ds st)).
  { induction ds as [|[d k] ds IH]; intros st C Inc; [exact C|].
    apply incl_cons_inv in Inc as [Here Tail]. apply IH; [now apply classified_add|exact Tail]. }
  assert (Insts : forall ins st, classified defs st ->
    incl (flat_map inst_temp_defs ins) defs -> classified defs (number_block_insts ins st)).
  { induction ins as [|i ins IH]; intros st C Inc; [exact C|].
    apply incl_app_inv in Inc as [Here Tail]. apply IH; [now apply Defs|exact Tail]. }
  assert (Blocks : forall bs st, classified defs st ->
    incl (flat_map (fun b => map phi_dest (b_phis b) ++
                       flat_map inst_temp_defs (b_insts b)) bs) defs ->
    classified defs (number_func_blocks bs st)).
  { induction bs as [|b bs IH]; intros st C Inc; [exact C|].
    apply incl_app_inv in Inc as [Here Tail]. apply incl_app_inv in Here as [Phi Ins].
    apply IH; [|exact Tail]. apply Insts; [|exact Ins]. now apply Phis. }
  apply Blocks; [apply Params|apply incl_appr, incl_refl].
  - split; [reflexivity|]. intros i k. unfold zmap_find_nat.
    rewrite ZF.empty_o. discriminate.
  - apply incl_appl, incl_refl.
Qed.

(** A client need only identify the live indices in the allocator's
    class table and exclude proof classes. Lowering then supplies
    the name and the actual register or spill offset of each one. *)
Theorem live_homes sy f p rm live :
  lower_function sy f = Some p ->
  let '(_,cm,rev_names,_) := number_func_blocks (fn_blocks f)
    (number_params (body_params f) (nm_empty, ZMap.empty class, [], O)) in
  let names := rev' rev_names in
  let rc := build_rctx (share_param_lowers f p) names cm rm in
  (forall i, In i live -> exists k, zmap_find_nat i cm = Some k /\ proof_class k = false) ->
  Amd64AllocatedState.numbered_homes rc names rm
    (Amd64AllocatedSpill.computed_slot_of rc names) live.
Proof.
  intro Lower.
  destruct (fused_blocks (fn_params f) (fn_blocks f)) as [bs|] eqn:Fused.
  2: unfold lower_function in Lower; rewrite Fused in Lower; discriminate.
  pose proof (lowered_homes sy f bs p rm live Fused Lower) as Homes.
  pose proof (Amd64AllocatedState.function_numbered f) as Numbered.
  pose proof (classified_function f) as Table.
  destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct Numbered as [_ [_ [Lookup _]]].
  destruct Table as [_ Classes].
  intros names rc Live. apply Homes.
  - intros i Here. destruct (Live i Here) as [k [Entry _]].
    exact (proj1 (Classes i k Entry)).
  - intros i n Here Number Spill. destruct (Live i Here) as [k [Entry Value]].
    destruct (Classes i k Entry) as [_ [m [Index Def]]].
    apply Lookup in Number. unfold rev' in Number. rewrite <- rev_alt, Index in Number.
    injection Number as <-.
    apply in_map_iff. exists (m,k). split; [reflexivity|].
    assert (Kept : In (m,k) (values_of (original_temps (body_params f) (fn_blocks f)))).
    { apply filter_In. split; [exact Def|]. cbn [snd]. now rewrite Value. }
    rewrite (fused_results_preserved _ _ _ _ Fused) in Kept.
    now apply filter_In in Kept as [Member _].
Qed.
