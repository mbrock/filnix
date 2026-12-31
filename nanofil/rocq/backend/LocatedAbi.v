(** The ABI can discard a [[span_test]] or a [[limit]] when fusion
    removes its last use. We recover the register scan of the fused
    block from the plan by accounting for each discarded result.
    The guard on the source module rules out lost reads of temporaries. *)

From Stdlib Require Import List Bool Lia Permutation.
From Nanofil Require Import Term Maps Syntax Cfg Semantics Validate.
From Backend Require Import Asm Plan Fuse Abi Layout Regs Amd64FullCheck Amd64ProofPrefix
  Located LocatedAllocation LocatedGraph LocatedScan LocatedBranch LocatedFlight LocatedStages.
Import ListNotations.
Local Open Scope list_scope.

Definition covered reads i := plain_inst i = true /\ retained_reads reads i.

(** Preparation can shorten the operand list of a check. It keeps
    the pointer from the original list and introduces no global. *)
Lemma prepared_covered reads xs :
  (forall i, In i xs -> covered reads i) ->
  forall i, In i (prepared_insts xs) -> covered reads i.
Proof.
  intros All i Member. apply in_flat_map in Member as (j & Site & Here).
  assert (Same : prepared_check j = i) by
    (destruct j; try contradiction; destruct Here as [E|[]]; exact E).
  subst i. specialize (All j Site).
  destruct (prepared_cases j) as [->|(q & lo & hi & r & al & args & -> & Kind)]; [exact All|].
  destruct All as [Plain _]. split; [|exact I].
  destruct Kind; cbn in Plain |- *; now rewrite ?andb_true_r in *.
Qed.

(** Only an instruction that survives fusion unchanged can still
    lose a read during ABI lowering. *)
Definition covered_fused reads fi :=
  match fi with
  | FPlain i => covered reads i
  | _ => True
  end.

Lemma step_covered reads single pr i rest fi take :
  covered reads i ->
  fused_step single pr i rest = Some (fi,take) -> covered_fused reads fi.
Proof.
  intros First. unfold fused_step. intro Step.
  match type of Step with
  | (match ?found with _ => _ end) = _ => destruct found as [[[q offset] p]|]
  end.
  - destruct (_ && _) in Step; [|discriminate].
    destruct (proven_access _ _ _ _) in Step; [|discriminate].
    injection Step as <- <-. exact I.
  - unfold fused_inst in Step.
    repeat match type of Step with
    | (match ?v with _ => _ end) = _ => destruct v
    end; try discriminate; injection Step as <- <-; try exact First; try exact I.
Qed.

(** Fusion advances by one instruction or two. The accumulator
    holds the instructions that we have already checked. *)
Lemma fused_covered reads single xs pr acc fis fuel :
  length xs <= fuel -> (forall i, In i xs -> covered reads i) ->
  (forall fi, In fi acc -> covered_fused reads fi) ->
  fused_insts single xs pr acc = Some fis ->
  forall fi, In fi fis -> covered_fused reads fi.
Proof.
  revert xs pr acc. induction fuel as [|fuel IH]; intros [|i rest] pr acc Bound All Acc Run.
  all: try solve [injection Run as <-; unfold rev'; rewrite <- rev_alt;
    intros fi Member; apply Acc; now apply in_rev].
  - cbn in Bound. lia.
  - rewrite fused_cons in Run.
    destruct (fused_step _ _ _ _) as [[head take]|] eqn:Step; [|discriminate].
    assert (Tail : forall j, In j rest -> covered reads j) by (intros j J; apply All; now right).
    refine (IH _ _ _ _ _ _ Run).
    + destruct take, rest; cbn [remaining tl length] in *; lia.
    + intros j J. apply Tail. destruct take; [destruct rest; [contradiction|right; exact J]|exact J].
    + intros fi [<-|Old]; [|now apply Acc].
      eapply step_covered; [apply All; now left|exact Step].
Qed.

(** Each pointer argument supplies two words, but both words read
    the same temporary. A single read suffices for the live set. *)
Lemma fast_reads args : incl (value_temps (map arg_value args)) (words_uses_acc (fast_args args) []).
Proof.
  rewrite word_reads. unfold fast_args. induction args as [|[k v] args IH]; [apply incl_refl|].
  cbn [map flat_map rev app arg_value] in *. rewrite flat_map_app. apply incl_app.
  - apply incl_appl. destruct k; cbn [flat_map word_uses]; unfold value_temps; cbn [flat_map];
      rewrite ?app_nil_r; unfold incl; intros n I; repeat rewrite in_app_iff; tauto.
  - now apply incl_appr.
Qed.

(** The address channel defines the pointer. Its [[capability]]
    channel does not introduce a second result name. *)
Lemma fast_defs r ret ch : fast_result r = Some (ret,ch) ->
  channels_defs ch = map fst (result_tos r).
Proof.
  unfold fast_result. destruct (return_protocol _); [|discriminate].
  destruct r as [|d k|rs].
  1: now injection 1 as _ <-.
  1: destruct k; now injection 1 as _ <-.
  destruct (existsb _ _); injection 1 as _ <-; cbn [channels_defs result_tos];
    match goal with |- ?lhs = _ => change (lhs = rev (@nil name) ++ map fst rs) end;
    generalize (@nil name); induction rs as [|[d k] rs IH]; intro acc.
  all: try solve [cbn; unfold rev'; now rewrite <- rev_alt, app_nil_r].
  all: destruct k; cbn [flat_map app fst snd keys_defs_acc typed_keys_defs_acc key_def_names rev_append map];
    rewrite IH; cbn [rev]; now rewrite <- app_assoc.
Qed.

Definition preserves fi pi := map fst (finst_defs fi) = pinst_defs pi /\
  helper (fused_event fi) = pinst_call pi /\ incl (finst_uses fi) (pinst_uses pi).

Lemma copy_filter sy f r args a : small_copy sy f r args = Some a ->
  exists d s n, a = ACopyFilter d s n r.
Proof.
  unfold small_copy. intro E. repeat match type of E with
  | (match ?v with _ => _ end) = _ => destruct v
  end; try discriminate; injection E as <-; eauto.
Qed.

Lemma direct_preserves sy payload reads r f args pi :
  lower_inst sy payload reads (FPlain (Call r (Global f) args)) = Some pi ->
  preserves (FPlain (Call r (Global f) args)) pi.
Proof.
  cbn [lower_inst]. destruct (call_symbol_signature _ _) as [sig|]; [|discriminate].
  destruct (direct_target _ _ _) as [target|]; [|discriminate].
  destruct (fast_result r) as [[ret ch]|] eqn:Result; [|discriminate].
  destruct (small_copy _ _ _ _) as [a|] eqn:Filter.
  1: destruct (copy_filter _ _ _ _ _ Filter) as (d & s & n & ->).
  all: injection 1 as <-; unfold preserves;
    cbn [app pinst_defs pinst_uses actions_defs_acc actions_uses_acc action_defs action_uses fst snd rev_append];
    unfold rev'; rewrite <- !rev_alt, !rev_involutive;
    split; [rewrite (fast_defs _ _ _ Result); destruct r; reflexivity|split; [reflexivity|apply fast_reads]].
Qed.

(** Dispatch can choose either calling convention. The allocator
    counts the function pointer and the fast argument words even
    when it also counts the converted cells of the generic packet. *)
Lemma dispatch_preserves sy payload reads r p args pi :
  lower_inst sy payload reads (FCall r p args) = Some pi -> preserves (FCall r p args) pi.
Proof.
  cbn [lower_inst]. destruct (call_signature _ _) as [sig|]; [|discriminate].
  destruct (fast_result r) as [[ret ch]|] eqn:Result; [|discriminate].
  injection 1 as <-. unfold preserves.
  cbn [pinst_defs pinst_uses actions_defs_acc actions_uses_acc action_defs action_uses fst snd rev_append].
  unfold rev'. rewrite <- !rev_alt, !rev_involutive, (fast_defs _ _ _ Result).
  split; [destruct r; reflexivity|]. split; [reflexivity|].
  cbn [finst_uses value_temps flat_map]. apply incl_app.
  - apply incl_appl. rewrite app_nil_r. apply incl_refl.
  - apply incl_appr. apply incl_appl. apply fast_reads.
Qed.

Local Ltac unchanged E :=
  left; injection E as <-; split; [reflexivity|split; [reflexivity|apply incl_refl || apply incl_nil_l]].

(** Lowering either preserves the scan or emits an empty action list.
    In the latter case the instruction reads no temporary and calls no helper. *)
Lemma lower_covered sy payload reads fi pi :
  covered_fused reads fi -> lower_inst sy payload reads fi = Some pi ->
  preserves fi pi \/ (pi = PAbi [] /\ finst_uses fi = [] /\ helper (fused_event fi) = RCallNone).
Proof.
  destruct fi as [i| | |]; intros Good Lower; try (unchanged Lower).
  2: left; exact (dispatch_preserves _ _ _ _ _ _ _ Lower).
  destruct Good as [Plain Keep].
  destruct i as [d k o args| | | |r callee args| | | | | |]; try discriminate; try (unchanged Lower).
  2: destruct callee; try discriminate; left; exact (direct_preserves _ _ _ _ _ _ _ Lower).
  cbn in Plain. apply andb_true_iff in Plain as [Args Op].
  destruct k, o; try discriminate; try (unchanged Lower).
  all: destruct args as [|x [|y xs]]; try (unchanged Lower).
  all: try solve [destruct xs; try discriminate; destruct x, y; unchanged Lower].
  all: try solve [destruct x; try discriminate; unchanged Lower].
  all: cbn in Lower; destruct (nm_mem d reads) eqn:Used; try discriminate; try (unchanged Lower).
  all: injection Lower as <-; right; split; [reflexivity|]; split; [exact (Keep Used)|reflexivity].
Qed.

(** An empty plan instruction carries live names across its position.
    We can restore the missing definition there because it occupies
    no register and therefore cannot collide with a live name. *)
Lemma abi_scan pm sy payload reads fis pis :
  (forall fi, In fi fis -> covered_fused reads fi) ->
  all_some (lower_inst sy payload reads) fis = Some pis ->
  stage pm (map fused_event fis) (map plan_event pis).
Proof.
  revert pis. induction fis as [|fi rest IH]; intros pis All Run; cbn [all_some] in Run.
  - injection Run as <-. exists []. split; [reflexivity|auto].
  - destruct (lower_inst _ _ _ _) as [pi|] eqn:Lower; [|discriminate].
    destruct (all_some _ _) as [tail|] eqn:Tail in Run; [|discriminate].
    injection Run as <-.
    destruct (IH tail ltac:(intros j J; apply All; now right) Tail) as (gone & Results & Expand).
    destruct (lower_covered _ _ _ _ _ (All fi (or_introl eq_refl)) Lower) as [(Defs & H & Use)|(-> & Silent & Call)].
    + exists gone. split.
      * cbn [map flat_map results fused_event plan_event]. rewrite Defs, <- app_assoc. now apply Permutation_app_head.
      * intros Gone tm rm bs ins outs before after (mid & [Carry Save Pair] & Rest).
        exists mid. split; [|now apply Expand]. constructor; cbn [fused_event plan_event reads_name results helper] in *.
        -- rewrite Defs. intros n t N [Read|Live]; apply (Carry _ _ N); [left; now apply Use|now right].
        -- rewrite H, Defs. intros n t N [[Call Read]|Live]; apply (Save _ _ N); [left; split; auto|now right].
        -- now rewrite Defs.
    + exists (results (fused_event fi) ++ gone). split.
      * cbn [map flat_map]. eapply Permutation_trans; [apply Permutation_app_head; exact Results|].
        apply Permutation_app_swap_app.
      * intros Gone tm rm bs ins outs before after (mid & [Carry _ _] & Rest).
        exists mid. split.
        -- constructor.
           ++ intros n t N Need. apply (Carry _ _ N). right.
              cbn [fused_event plan_event reads_name pinst_uses] in Need.
              rewrite Silent in Need. destruct Need as [[]|[Live _]]. split; [exact Live|auto].
           ++ intros n t N [[C _]|[C _]]; congruence.
           ++ intros n t d u N [_ [r R]] _ _ D. exfalso. apply (Gone _ _ R). apply in_or_app. now left.
        -- apply Expand; [|exact Rest]. intros n r R D. apply (Gone _ _ R). apply in_or_app. now right.
Qed.

Theorem abi_stage md : plain_module md -> no_dropped_reads md -> abi_statement md.
Proof.
  intros Plain Guard f pl rc fs b fis payload pis (Fun & Plan & Context & Blocks & Site) Fused Lower.
  pose proof (Plain f Fun) as All. unfold plain_function in All.
  apply forallb_forall with (x := b) in All; [|exact Site].
  apply andb_true_iff in All as [Body _]. apply andb_true_iff in Body as [_ Insts].
  eapply abi_scan; [|exact Lower].
  eapply fused_covered; [apply le_n| | |exact Fused].
  - apply prepared_covered. intros i Here. split.
    + now apply forallb_forall with (x := i) in Insts.
    + exact (Guard f pl rc fs b i Fun Plan Context Blocks Site Here).
  - intros fi [].
Qed.
