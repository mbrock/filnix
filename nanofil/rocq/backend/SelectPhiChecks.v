(** A [[phi]] reads its input on the incoming edge, even if no
    instruction in either block mentions the input. That read keeps
    the definition through fusion. We use its allocated home and
    the class the validator checked to recover the emitted moves. *)
From Stdlib Require Import List Bool.
From Nanofil Require Import Term Maps Syntax Semantics Validate Cfg Walk Dominance.
From Backend Require Import Plan Fuse Abi Layout Emit EmitInst Regs Amd64Survives
  Amd64StaticUsesLines Amd64EmitAllocation Amd64Lowering Amd64AllocatedState
  Located LocatedAllocation SelectLayout SelectDriver SelectFamilies SelectOperands
  SelectMoveSchedule SelectMoveBindings RegsProof.
From Backend Require Amd64AllocatedClasses Amd64AllocatedDestination Amd64AllocatedDefs
  LocatedBindings LocatedCuts LocatedSlots SelectDemand SelectJumpInput SelectJumpRead
  SelectPhiTable SelectPhiHomes SelectOrigin SelectPhi SelectHomes.
Import ListNotations.

(** Once the scheduler emits a line, every later step retains it.
    A ready move emits at least one line. Breaking a cycle does too,
    since a physical destination cannot be the cycle temporary. *)
Lemma prefix fuel ms acc : compile_pmoves_fuel fuel ms acc = [] -> acc = [].
Proof.
  revert ms acc. induction fuel as [|fuel IH]; intros [|m ms] acc H;
    cbn [compile_pmoves_fuel] in H.
  - unfold rev' in H. rewrite <- rev_alt in H. now rewrite <- (rev_involutive acc),H.
  - rewrite rev_append_rev in H. apply app_eq_nil in H as [_ Bad]. discriminate.
  - unfold rev' in H. rewrite <- rev_alt in H. now rewrite <- (rev_involutive acc),H.
  - destruct (pick_ready_pmove _ _) as [[a rest]|] in H;
      apply IH in H; rewrite rev_append_rev in H; now apply app_eq_nil in H as [_ H].
Qed.

Lemma emitted m : emit_one_pmove m <> [].
Proof.
  destruct m as [[] w [] [[]|z|g]]; try discriminate;
    cbn [emit_one_pmove pmv_half pmv_dst pmv_src negb]; try discriminate.
  all: try destruct (integer_immediate false z); try discriminate;
    unfold load_const_reg; repeat match goal with |- context [if ?c then _ else _] => destruct c end; discriminate.
Qed.

Lemma silent ops : forallb real ops = true -> compile_pmoves (map move ops) = [] ->
  forall op, In op ops -> pmove_is_nop (move op) = true.
Proof.
  intros Real Empty op Member. destruct (pmove_is_nop (move op)) eqn:E; [reflexivity|].
  exfalso. unfold compile_pmoves in Empty. rewrite drop_nop_pmoves_acc_eq in Empty. cbn [rev app] in Empty.
  assert (InMove : In (move op) (filter (fun m => negb (pmove_is_nop m)) (map move ops))).
  { apply filter_In. split; [now apply in_map|now rewrite E]. }
  destruct (filter _ _) as [|m ms] eqn:Keep; [contradiction|].
  cbn [compile_pmoves_fuel] in Empty. destruct (pick_ready_pmove _ _) as [[a rest]|] in Empty;
    apply prefix in Empty; rewrite <- rev_alt in Empty; apply (f_equal (@rev _)) in Empty; rewrite rev_involutive in Empty.
  - exact (emitted a Empty).
  - assert (Head : In m (map move ops)).
    { assert (I : In m (filter (fun q => negb (pmove_is_nop q)) (map move ops))) by (rewrite Keep; now left).
      now apply filter_In in I as [I _]. }
    apply in_map_iff in Head as ([h o] & <- & I). apply forallb_forall with (x:=(h,o)) in Real; [|exact I].
    destruct h,o; discriminate.
Qed.

Lemma same h g half : real (h,Source half g) = true ->
  pmove_is_nop (move (h,Source half g)) = true -> SelectHomes.same_home h g = true.
Proof.
  intros Real Nop. apply andb_true_iff in Real as [H _]. apply andb_true_iff in Nop as [Eq _].
  apply pm_loc_eqb_spec in Eq. assert (h = g) by (apply loc_eq; assumption). subst g.
  destruct h as [r|off|]; [now destruct r|apply BinInt.Z.eqb_refl|discriminate].
Qed.

(** A constant or a narrowing conversion always needs a move.
    A pointer can stay in place only if both halves stay in place. *)
Lemma coalesced pm p ps : forallb (supports pm p) ps = true -> forallb real (operations pm p ps) = true ->
  compile_pmoves (map move (operations pm p ps)) = [] -> forallb (SelectPhi.coalesced pm p) ps = true.
Proof.
  intros Support Real Empty. apply forallb_forall. intros [d k pairs] I.
  apply forallb_forall with (x:=Phi d k pairs) in Support; [|exact I].
  assert (Each : forall op, In op (requests pm p (Phi d k pairs)) ->
    real op = true /\ pmove_is_nop (move op) = true).
  { intros op O. assert (InOp : In op (operations pm p ps)) by (apply request_in; now exists (Phi d k pairs)).
    split; [exact (proj1 (forallb_forall _ _) Real _ InOp)|exact (silent _ Real Empty _ InOp)]. }
  unfold supports in Support. apply andb_true_iff in Support as [Kinds Use].
  apply andb_true_iff in Kinds as [Dst Kind]. unfold requests in Each. unfold SelectPhi.coalesced.
  destruct (lookup p pairs) as [[n|z|g]|]; try discriminate.
  - fold (typed pm n k) (typed pm d k). rewrite Dst.
    pose proof (Each _ (or_introl eq_refl)) as [R N].
    destruct (typed pm n k); [|unfold pmove_is_nop in N; cbn [move pmv_src pmv_dst pmv_half pmv_src_w] in N; rewrite andb_false_r in N; discriminate].
    destruct k; try discriminate; cbn [primary] in R,N;
      try solve [rewrite (same _ _ _ R N); reflexivity].
    + destruct (Each _ (or_intror (or_introl eq_refl))) as [L M].
      rewrite (same _ _ _ R N),(same _ _ _ L M). reflexivity.
    + unfold pmove_is_nop in N. cbn [move pmv_src pmv_dst pmv_half pmv_src_w] in N. rewrite andb_false_r in N. discriminate.
  - pose proof (Each _ (or_introl eq_refl)) as [_ N]. destruct k; discriminate.
Qed.

Section Edge.
Context (md : Syntax.module) (x : plan_item).
Let f := fn x.
Let pl := lowered x.
Let rc := context x.
Let pm := allocated_placement f pl rc.
Hypothesis V : valid md = Some true.
Hypothesis M : In (IFunc f) md.
Hypothesis Lw : lower_function (module_symbols md) f = Some pl.
Hypothesis C : allocated_context (module_symbols md) f pl = Some rc.

(** Numbering includes the hidden variadic parameter. Uniqueness in
    the full inventory makes the recorded class unambiguous. *)
Lemma width n k : typed pm n k = true -> temp_is_w rc n = class_eqb k W.
Proof.
  intros T. apply existsb_exists in T as ([d j] & D & Test).
  cbn [fst snd] in Test. apply andb_true_iff in Test as [N K].
  apply name_eqb_true in N. subst d. apply Interval.class_eqb_true in K. subst j.
  pose proof (Amd64AllocatedClasses.numbered_definition f n k D) as Number.
  pose proof (function_numbered f) as Numbered. unfold allocated_context in C.
  destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct Number as (i & t & _ & At & Class & Def).
  pose proof (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ V M) D Def) as Eq. subst t.
  destruct (function_registers _ _ _ _ _) as [rm|]; [|discriminate].
  injection C as Eq. unfold temp_is_w. rewrite <- Eq. cbn [rc_class].
  rewrite (Amd64AllocatedDestination.chosen_class _ _ _ _ _ _ _ (proj1 (proj2 Numbered)) At Class).
  now destruct k.
Qed.

Section Incoming.
Context (pred b : block) (Pr : In pred (fn_blocks f)) (B : In b (fn_blocks f))
  (EdgeIn : In (b_label b) (succ_labels (b_jump pred))).
Let p := b_label pred.

Lemma kind d k pairs : In (Phi d k pairs) (b_phis b) ->
  proof_class k = false /\ k <> Extended.
Proof.
  intro I. pose proof (proj1 (LocatedBindings.restrictions _ _ V M)) as H.
  apply andb_true_iff in H as [_ H]. apply forallb_forall with (x:=b) in H; [|exact B].
  apply andb_true_iff in H as [H _]. apply forallb_forall with (x:=Phi d k pairs) in H; [|exact I].
  split; [now apply negb_true_iff|]. intro Eq. subst k.
  assert (Ext : extended_crosses f = false).
  { pose proof (validated_function _ _ V M) as Ok. unfold valid_func in Ok.
    destruct (fn_blocks f); [discriminate|]. destruct (block_intervals _); [|discriminate].
    repeat rewrite andb_true_iff in Ok. apply negb_true_iff. tauto. }
  unfold extended_crosses in Ext. apply orb_false_iff in Ext as [_ No].
  apply Bool.not_true_iff_false in No. apply No. apply existsb_exists. exists b. split; [exact B|].
  apply orb_true_iff. left. apply existsb_exists. now exists (Phi d Extended pairs).
Qed.

Lemma home n k : In (n,k) (temp_defs f) -> proof_class k = false ->
  In n (materialized f (allocated_blocks pl)) ->
  typed pm n k = true /\ physical_home (pm_home pm n) = true /\
  (k = P -> exists off, pm_lower pm n = HSlot off).
Proof.
  intros Def Class Kept.
  destruct (SelectJumpInput.home md _ x V M Lw C _ _ Def Class Kept) as [Word Root].
  unfold word_input,register_input,spilled in Word. unfold root_slot in Root.
  change (placement_of x) with pm in Word,Root. split.
  - apply existsb_exists. exists (n,k). split; [exact (LocatedBindings.inventory_in _ _ Def)|].
    cbn [fst snd]. rewrite term_eqb_refl. now destruct k.
  - split; [destruct (pm_home pm n); discriminate || reflexivity|].
    intro Eq. specialize (Root Eq). destruct (pm_lower pm n); discriminate || eauto.
Qed.

(** The ABI counts the read before deciding whether to keep an
    auxiliary result. The selector counts it again before fusing
    adjacent instructions. The same pair witnesses both counts. *)
Lemma retained d k pairs n t : In (Phi d k pairs) (b_phis b) -> lookup p pairs = Some (Tmp n) ->
  In (n,t) (function_temps f) -> proof_class t = false -> In n (materialized f (allocated_blocks pl)).
Proof.
  intros I Get Def Class.
  assert (Origin : exists fs payload, fused_blocks (fn_params f) (fn_blocks f) = Some fs /\
    all_some (lower_block (module_symbols md) payload (fn_ret f) (pl_return pl) (auxiliary_reads fs)) fs = Some (pl_blocks pl)).
  { unfold lower_function in Lw. repeat match type of Lw with
    | (match ?v with _ => _ end) = _ => destruct v eqn:?
    end; try discriminate. injection Lw as Eq. rewrite <- Eq. cbn [pl_blocks pl_return]. eauto. }
  destruct Origin as (fs & payload & Fuse & All).
  destruct (LocatedSlots.fused_member _ _ _ Fuse B) as (fis & _ & Here).
  assert (Read : In n (flat_map fused_reads fs)).
  { apply in_flat_map. eexists. split; [exact Here|]. apply in_or_app. right. apply in_or_app. left.
    apply in_flat_map. exists (Phi d k pairs). split; [exact I|].
    apply lookup_some_in in Get as (q & _ & Pair). apply in_flat_map. exists (Tmp n).
    split; [exact (in_map snd _ _ Pair)|now left]. }
  assert (Keep : In n (flat_map before_defs (pl_blocks pl)) -> In n (flat_map after_defs (allocated_blocks pl))).
  { apply SelectDemand.plan_order. destruct (all_some_in _ _ _ _ All Here) as (pb & Lower & Block).
    exists pb. split; [exact Block|]. intro Size. right. exists d,k,pairs,p. split; [|exact Get].
    unfold lower_block in Lower. destruct (all_some _ _) in Lower; [|discriminate]. injection Lower as <-. exact I. }
  assert (Value : In (n,t) (Amd64AllocatedDefs.values_of (Amd64AllocatedDefs.original_temps (body_params f) (fn_blocks f)))).
  { apply filter_In. split; [exact Def|]. cbn [snd]. now rewrite Class. }
  rewrite (Amd64AllocatedDefs.fused_results_preserved _ _ _ _ Fuse) in Value.
  apply filter_In in Value as [Value _]. apply in_app_iff in Value as [Param|Body]; apply in_or_app.
  - left. apply in_map_iff in Param as ([a v] & Eq & H). injection Eq as <- <-. apply in_map_iff. now exists (a,v).
  - right. apply in_flat_map in Body as (fb & Member & D).
    destruct (all_some_in _ _ _ _ All Member) as (pb & Lower & Block).
    unfold lower_block in Lower. destruct (all_some _ _) as [pis|] eqn:Run in Lower; [|discriminate].
    injection Lower as <-. apply in_app_iff in D as [Phi|Result].
    + apply in_flat_map. rewrite allocated_blocks_map. apply in_map with (f:=build_eblock (plan_read_counts_acc (pl_blocks pl) nm_empty)) in Block.
      eexists. split; [exact Block|]. apply in_or_app. left. rewrite (proj2 (selected_header _ _)).
      apply in_map_iff in Phi as ([r a ps] & Eq & H). injection Eq as <- <-. apply in_map_iff. now exists (Syntax.Phi r a ps).
    + apply in_flat_map in Result as (fi & Inst & R). destruct (all_some_in _ _ _ _ Run Inst) as (pi & L & H).
      assert (Survives : In n (flat_map after_defs (allocated_blocks pl))).
      { apply Keep. apply in_flat_map. eexists. split; [exact Block|]. apply in_flat_map. exists pi. split; [exact H|].
        eapply SelectJumpRead.result; [exact Member|exact Inst|exact L|exact Read|]. apply in_map_iff. now exists (n,t). }
      apply in_flat_map in Survives as (e & E & D). apply in_flat_map. exists e. split; [exact E|]. apply in_or_app. now right.
Qed.

Lemma one d k pairs : In (Phi d k pairs) (b_phis b) ->
  supports pm p (Phi d k pairs) = true /\ forallb real (requests pm p (Phi d k pairs)) = true.
Proof.
  intro I. destruct (kind _ _ _ I) as [Class Small].
  assert (Def : In (d,k) (temp_defs f)).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [exact B|].
    apply in_or_app. left. apply in_map_iff. now exists (Phi d k pairs). }
  assert (Dest : In d (materialized f (allocated_blocks pl))).
  { destruct (In_nth_error _ _ B) as (i & At).
    destruct (block_groups _ _ _ _ (lower_aligned _ _ _ Lw) At) as (eb & gs & E & _ & Phis & _).
    apply in_or_app. right. apply in_flat_map. exists eb. split; [now apply nth_error_In in E|].
    apply in_or_app. left. rewrite <- Phis. apply in_map_iff. now exists (Phi d k pairs). }
  destruct (home _ _ Def Class Dest) as (T & D & Root).
  destruct (SelectPhiTable.incoming _ _ _ _ _ _ _ V M Pr B EdgeIn I) as (v & _ & Get & Use).
  fold p in Get. unfold supports,requests. rewrite Get,T.
  destruct v as [n|z|g]; [| |discriminate].
  - unfold valid_use in Use. destruct (lookup n (temp_defs f)) as [t|] eqn:E; [|discriminate].
    destruct (lookup_some_in _ _ _ _ E) as (q & Name & Src). apply name_eqb_true in Name. subst q.
    assert (Value : proof_class t = false) by (destruct k,t; discriminate || reflexivity).
    pose proof (retained _ _ _ _ _ I Get (LocatedBindings.inventory_in _ _ Src) Value) as Keep.
    destruct (home _ _ Src Value Keep) as (Ty & S & Low).
    destruct k,t; try discriminate; try contradiction; rewrite Ty,S; unfold real;
      cbn [forallb primary fst snd class_eqb andb orb]; rewrite D; try rewrite S; try now split.
    + destruct (typed pm n W); rewrite S; now split.
    + destruct (Root eq_refl) as [a A]. destruct (Low eq_refl) as [c G]. rewrite A,G. now split.
  - destruct k; try discriminate; try contradiction; unfold real; cbn [forallb fst snd]; rewrite D; try now split.
    destruct (Root eq_refl) as [a A]. rewrite A. now split.
Qed.

Theorem checks : forallb (supports pm p) (b_phis b) = true /\
  forallb real (operations pm p (b_phis b)) = true.
Proof.
  split; apply forallb_forall.
  - intros [d k pairs] I. exact (proj1 (one _ _ _ I)).
  - intros op H. apply request_in in H as ([d k pairs] & I & R).
    exact (proj1 (forallb_forall _ _) (proj2 (one _ _ _ I)) _ R).
Qed.

Theorem lines l tag : find_block l (fn_blocks f) = Some b ->
  redge_moves rc p (To l) tag = compile_pmoves (map move (operations pm p (b_phis b))).
Proof.
  intro Found. exact (SelectPhiHomes.lines _ _ _ _ _ _ _ _ V M Lw C Found width (proj1 checks) (proj2 checks)).
Qed.
End Incoming.

(** An allocated branch keeps the targets of its source jump, even
    when it absorbs a comparison. We use the ordinary edge to name
    just the moves that precede a possible poll. *)
Theorem ordinary eb t tag : In eb (allocated_blocks pl) -> In t (ejump_targets (eb_jump eb)) ->
  let l := edge_label t in
  exists b, find_block l (fn_blocks f) = Some b /\
    forallb (supports pm (eb_label eb)) (b_phis b) = true /\
    forallb real (operations pm (eb_label eb) (b_phis b)) = true /\
    redge_moves rc (eb_label eb) (To l) tag = compile_pmoves (map move (operations pm (eb_label eb) (b_phis b))).
Proof.
  intros Block Target l.
  destruct (SelectOrigin.block_source _ _ _ _ Lw Block) as (pred & gs & Pr & Label & _ & _ & _ & Targets & _).
  rewrite Targets in Target. rewrite <- Label.
  assert (Member : In l (labels f)).
  { unfold l. destruct (LocatedBindings.block_checks _ _ _ V M Pr) as (_ & _ & Jump).
    apply mem_in. destruct (b_jump pred); try contradiction; cbn [valid_jump] in Jump;
      repeat rewrite andb_true_iff in Jump; cbn [jump_targets In] in Target;
      repeat destruct Target as [<-|Target]; tauto. }
  assert (Found : exists b, find_block l (fn_blocks f) = Some b).
  { unfold labels in Member. clear -Member. induction (fn_blocks f) as [|b bs IH]; [contradiction|].
    cbn [find_block]. destruct (name_eqb (b_label b) l) eqn:E; [eexists; reflexivity|].
    apply IH. destruct Member as [Eq|I]; [apply name_eqb_true in Eq; congruence|exact I]. }
  destruct Found as [b Found]. destruct (find_block_in _ _ _ Found) as [B Name].
  assert (EdgeIn : In (b_label b) (succ_labels (b_jump pred))).
  { rewrite Name. exact (in_map edge_label _ _ Target). }
  exists b. split; [exact Found|]. destruct (checks pred b Pr B EdgeIn) as [Support Real].
  split; [exact Support|]. split; [exact Real|]. exact (lines pred b Pr B EdgeIn l tag Found).
Qed.

Theorem zero eb t tag b : In eb (allocated_blocks pl) -> In t (ejump_targets (eb_jump eb)) ->
  find_block (edge_label t) (fn_blocks f) = Some b -> redge_moves rc (eb_label eb) (To (edge_label t)) tag = [] ->
  forallb (SelectPhi.coalesced pm (eb_label eb)) (b_phis b) = true.
Proof.
  intros Block Target Found Empty. destruct (ordinary eb t tag Block Target) as (dst & F & S & R & Lines).
  rewrite Found in F. injection F as <-. apply coalesced; congruence.
Qed.
End Edge.
