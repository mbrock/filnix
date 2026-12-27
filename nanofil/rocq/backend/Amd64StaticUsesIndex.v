(** Which instruction in the plan belongs to a particular
    [[raw-access|raw access]] in the final IR? Identical
    operations can occur more than once in a block. We count
    the preceding instructions that survive fusion so that an
    occurrence keeps its own index even in that case.

    The compiler discards source locations. A test and its
    first use produce one instruction, which we count at the
    use. This convention gives the index of the resulting
    instruction directly at the position of the access. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate Evidence Walk Single Invariant.
From Backend Require Import Plan Abi Layout Amd64Lowering Amd64ProofSources Amd64ProofMaps
  Amd64ProofPrefix Amd64ReusedPlan Amd64ReusePosition Amd64PairedLines
  Amd64StaticUses.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Counting the instructions

    Every validator step consumes one or two instructions.
    When it consumes two, the second is an access, a touch
    or a call. A source location cannot take its place. *)

Definition counted i := negb (location i || pass_special i).
Definition plan_count ins := length (filter counted ins).
Definition plan_index ins k := plan_count (firstn k ins).

Local Lemma second_kept s i a rest live tail after :
  pass_special i = true ->
  checked_inst_rest s i (a :: rest) live = Some (tail,after) ->
  location a = false.
Proof.
  intros Special Valid. destruct a; try reflexivity.
  destruct (check_fact i) as [fa|] eqn:Fact.
  - destruct (access_fact_some _ _ Fact) as [fb Access].
    destruct (checked_inst_rest_check _ _ _ _ _ _ _ _ Fact Access Valid)
      as (a & Eq & Use & _). injection Eq as <- _. discriminate Use.
  - destruct (pass_special_cases _ Special Fact) as [Local|Function].
    + destruct i as [q k o args| | | | | | | | | | ]; try discriminate Local.
      destruct k; try discriminate Local. destruct o; try discriminate Local.
      destruct args; try discriminate Local.
      destruct (checked_inst_rest_local_cov _ _ _ _ _ _ _ _ _ _ _ Valid)
        as (a & Eq & Cover & _). injection Eq as <- _. discriminate Cover.
    + destruct i as [q k o args| | | | | | | | | | ]; try discriminate Function.
      destruct k; try discriminate Function. destruct o; try discriminate Function.
      destruct (checked_inst_rest_function_rest _ _ _ _ _ _ _ Valid)
        as (_ & result & xs & Eq). discriminate Eq.
Qed.

Lemma counted_step s i rest live tail after :
  checked_inst_rest s i rest live = Some (tail,after) ->
  plan_count (i :: rest) =
    if location i then plan_count tail else S (plan_count tail).
Proof.
  intro Step. pose proof (checked_width _ _ _ _ _ _ Step) as Width.
  unfold plan_count. cbn [filter]. unfold counted.
  destruct (pass_special i) eqn:Special.
  - destruct Width as (a & -> & Plain).
    pose proof (second_kept _ _ _ _ _ _ _ Special Step) as Keep.
    assert (location i = false) as Start by (destruct i; try reflexivity; discriminate).
    cbn [filter]. now rewrite Start, Keep, Plain.
  - subst tail. destruct (location i); reflexivity.
Qed.

Lemma fused_count s single ins live out pr acc code :
  walks s ins live out ->
  Fuse.fused_insts single (Fuse.prepared_insts ins) pr acc = Some code ->
  length code = length acc + plan_count ins.
Proof.
  intros [fuel Walk] Run. revert ins live pr acc Walk Run.
  induction fuel as [|fuel IH]; intros [|i rest] live pr acc Walk Run.
  all: try (cbn [Fuse.prepared_insts flat_map Fuse.fused_insts] in Run;
       injection Run as <-; unfold rev'; rewrite <- rev_alt, length_rev, Nat.add_0_r; reflexivity).
  - discriminate Walk.
  - cbn [checked_insts] in Walk.
    destruct (checked_inst_rest _ _ _ _) as [[tail after]|] eqn:Step; [|discriminate].
    rewrite (counted_step _ _ _ _ _ _ Step). rewrite prepared_cons in Run.
    destruct (location i) eqn:Loc.
    + destruct i; try discriminate Loc. cbn [checked_inst_rest] in Step.
      injection Step as <- <-. exact (IH _ _ _ _ Walk Run).
    + rewrite fused_cons in Run.
      destruct (Fuse.fused_step _ _ _ _) as [[fi take]|] eqn:Select; [|discriminate].
      rewrite (Amd64ProofPrefix.fusion_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ Step Select Run) in Run.
      pose proof (IH _ _ _ _ Walk Run) as Size. cbn [length fst] in Size. lia.
Qed.

Lemma pending_special ins k test :
  pending_check ins k = Some test -> pass_special test = true.
Proof.
  destruct k as [|j]; [discriminate|]. cbn [pending_check].
  destruct (nth_error ins j) as [i|]; [|discriminate].
  destruct (pass_special i) eqn:Special; [|discriminate]. intro Eq. now injection Eq as <-.
Qed.

Lemma count_at_position ins k raw rest :
  skipn k ins = raw :: rest ->
  plan_count ins = plan_index ins k +
    plan_count (step_tail (pending_check ins k) (raw :: rest)).
Proof.
  intro Here. unfold plan_index, plan_count.
  rewrite <- (firstn_skipn k ins) at 1.
  rewrite filter_app, length_app, Here. f_equal.
  destruct (pending_check ins k) as [test|] eqn:Pending; [|reflexivity].
  cbn [step_tail filter]. unfold counted.
  now rewrite (pending_special _ _ _ Pending), orb_true_r.
Qed.

(** ## The index in the fused block

    Fusion prepends each instruction to a reversed accumulator.
    Once it has done so, the length of the previous accumulator
    is the index of the instruction in the final list. *)

Lemma fused_prefix_kept single ins pr acc code :
  Fuse.fused_insts single ins pr acc = Some code ->
  exists post, code = rev acc ++ post.
Proof.
  revert ins pr acc. fix IH 1. intros [|i rest] pr acc Run.
  - cbn [Fuse.fused_insts] in Run. clear IH. injection Run as <-.
    exists []. unfold rev'. now rewrite <- rev_alt, app_nil_r.
  - rewrite fused_cons in Run.
    destruct (Fuse.fused_step _ _ _ _) as [[fi take]|]; [|discriminate].
    enough (exists tail, code = rev (fi :: acc) ++ tail) as Later.
    { destruct Later as (tail & Eq). exists (fi :: tail).
      cbn [rev] in Eq. now rewrite <- app_assoc in Eq. }
    destruct take.
    + destruct rest as [|j tail].
      * cbn [remaining tl Fuse.fused_insts] in Run. clear IH. injection Run as <-.
        exists []. unfold rev'. now rewrite <- rev_alt, app_nil_r.
      * exact (IH tail _ _ Run).
    + exact (IH rest _ _ Run).
Qed.

Lemma fused_at_index single ins pr fi acc code :
  Fuse.fused_insts single ins pr (fi :: acc) = Some code ->
  nth_error code (length acc) = Some fi.
Proof.
  intro Run. destruct (fused_prefix_kept _ _ _ _ _ Run) as (post & ->).
  cbn [rev]. rewrite <- app_assoc, nth_error_app2, length_rev by now rewrite length_rev.
  now rewrite Nat.sub_diag.
Qed.

(** The instruction at this index either contains the paired
    check or reloads the pointer in the live fact. In both
    cases we retain the access selected for this proof name. *)
Definition fused_use md f b k raw q fi :=
  match pending_check (b_insts b) k with
  | Some test => exists c ac, fi = FFused c ac /\ paired_access test raw q c ac
  | None =>
      exists live fa ac,
        position_facts md f b k = Some (live,None) /\
        fact_of q live = Some fa /\ fi = FReused ac /\
        Fuse.proven_access Fuse.Heap raw q (AtValue (f_p fa)) = Some ac
  end.

Theorem fused_use_at md f b k raw rest q x off need ins :
  checked_module md -> In (IFunc f) md -> In b (fn_blocks f) ->
  skipn k (b_insts b) = raw :: rest ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  Fuse.fused_insts (single_table f) (Fuse.prepared_insts (b_insts b)) Fuse.proofs_empty [] =
    Some ins ->
  exists fi,
    nth_error ins (plan_index (b_insts b) k) = Some fi /\
    fused_use md f b k raw q fi.
Proof.
  intros Md Fn Block Here Raw Built.
  destruct (validated_position _ _ _ _ _ _ Md Fn Block Here)
    as (entry & live & out & _ & At & Source & Prefix & _ & Walk).
  destruct (matching_prefix _ _ _ _ _ _ _ Block Source Built Prefix)
    as (_ & Sources & pr & acc & _ & Run & Agree).
  assert (Index : plan_index (b_insts b) k = length acc).
  { destruct (validated_entry _ _ _ Md Fn (member_block _ _ _ Md Fn Block))
      as (entry0 & out0 & _ & _ & _ & Whole).
    pose proof (fused_count _ _ _ _ _ _ _ _ Whole Built) as Total.
    pose proof (fused_count _ _ _ _ _ _ _ _ Walk Run) as Remaining.
    rewrite (count_at_position _ _ _ _ Here) in Total. cbn [length] in Total. lia. }
  rewrite Index. unfold fused_use.
  destruct (pending_check (b_insts b) k) as [test|] eqn:Pending.
  - cbn [step_tail] in Run, Walk.
    destruct (walks_cons _ _ _ _ _ Walk) as (tail & after & Step & _).
    destruct (Amd64PairedLines.memory_test _ _ _ _ _ _ _ _ _ _ _
      (pending_special _ _ _ Pending) Step Raw)
      as (Keep & d & c & args & Prepared & Fresh).
    rewrite prepared_cons, Keep, Prepared,
      (Amd64PairedLines.raw_prepared _ _ _ _ _ _ Raw), fused_cons in Run.
    unfold Fuse.fused_step in Run. rewrite Fresh in Run. cbn beta iota in Run.
    destruct (Fuse.fused_inst _ _) as [[fi take]|] eqn:Select; [|discriminate].
    destruct (Amd64PairedLines.fused_pair _ _ _ _ _ _ _ _ _ _ _ _ Prepared Raw Select)
      as (ac & -> & -> & Pair).
    exists (FFused c ac). split; [exact (fused_at_index _ _ _ _ _ _ Run)|].
    exists c,ac. now split.
  - cbn [step_tail] in Run, Walk.
    destruct (walks_cons _ _ _ _ _ Walk) as (tail & after & Valid & _).
    rewrite checked_inst_rest_generic in Valid by exact (raw_access_not_special _ _ Raw).
    destruct (generic_rest_shape _ _ _ _ _ _ Valid) as [_ [_ Lookup]].
    destruct (Lookup _ _ _ _ Raw) as (fa & Fact & _).
    destruct (emitted_operand _ _ _ _ _ _ _ _ _ _ Raw Run)
      as (p & ac & Selected & Access & _ & End).
    exists (FReused ac). split; [exact (fused_at_index _ _ _ _ _ _ End)|].
    exists live,fa,ac. split; [exact At|]. split; [exact Fact|]. split; [reflexivity|].
    now rewrite (operand_agrees _ _ _ _ _ _ _ Sources Agree Fact Selected).
Qed.

(** ## The same index in the plan

    ABI lowering transforms each block and each instruction
    in place. We keep the block ordinal as well as the
    instruction index. *)

Lemma all_some_index {A B} (f : A -> option B) xs ys j x :
  Plan.all_some f xs = Some ys -> nth_error xs j = Some x ->
  exists y, nth_error ys j = Some y /\ f x = Some y.
Proof.
  revert ys j. induction xs as [|a xs IH]; intros ys [|j] Built At; try discriminate At.
  all: cbn [Plan.all_some] in Built;
    destruct (f a) as [b|] eqn:Step; [|discriminate];
    destruct (Plan.all_some _ _) as [bs|] eqn:Tail; [|discriminate]; injection Built as <-.
  - injection At as ->. exists b. now split.
  - exact (IH _ _ eq_refl At).
Qed.

Lemma lowered_block_at sy f pl ordinal b :
  lower_function sy f = Some pl -> nth_error (fn_blocks f) ordinal = Some b ->
  exists pb ins,
    nth_error (pl_blocks pl) ordinal = Some pb /\ pb_label pb = b_label b /\
    Fuse.fused_insts (single_table f) (Fuse.prepared_insts (b_insts b)) Fuse.proofs_empty [] =
      Some ins /\
    forall j fi, nth_error ins j = Some fi ->
      (forall payload reads, lower_inst sy payload reads fi = Some (PInst fi)) ->
      nth_error (pb_insts pb) j = Some (PInst fi).
Proof.
  unfold lower_function. intros Done Block.
  destruct (Fuse.fused_blocks _ _) as [bs|] eqn:Fused; [|discriminate].
  destruct (signature _ _) as [sig|]; [|discriminate].
  destruct (return_protocol _) as [ret|]; [|discriminate].
  destruct (frame_of _ _ _ _) as [fr|]; [|discriminate].
  destruct (all_some _ _) as [blocks|] eqn:Lower; [|discriminate].
  destruct (public_object _) as [obj|]; [|discriminate]. injection Done as <-.
  unfold Fuse.fused_blocks in Fused.
  pose proof (nth_error_map Fuse.prepared_block ordinal (fn_blocks f)) as Prepared.
  rewrite Block in Prepared.
  destruct (all_some_index _ _ _ _ _ Fused Prepared) as (fb & Here & Step).
  cbn [Fuse.prepared_block b_insts] in Step.
  destruct (Fuse.fused_insts _ _ _ _) as [ins|] eqn:Emit in Step; [|discriminate].
  injection Step as <-.
  destruct (all_some_index _ _ _ _ _ Lower Here) as (pb & At & Body).
  unfold lower_block in Body. cbn [Fuse.fb_insts] in Body.
  destruct (all_some _ _) as [ps|] eqn:Acts in Body; [|discriminate].
  injection Body as <-. eexists. exists ins. split; [exact At|].
  split; [reflexivity|]. split; [exact Emit|]. intros j fi Use Stable.
  destruct (all_some_index _ _ _ _ _ Acts Use) as (pi & InPlan & Result).
  rewrite Stable in Result. now injection Result as <-.
Qed.

Theorem indexed_use sy md f pl ordinal b k raw rest q x off need :
  Validate.valid md = Some true -> In (IFunc f) md ->
  nth_error (fn_blocks f) ordinal = Some b ->
  skipn k (b_insts b) = raw :: rest ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  lower_function sy f = Some pl ->
  exists pb fi,
    nth_error (pl_blocks pl) ordinal = Some pb /\ pb_label pb = b_label b /\
    nth_error (pb_insts pb) (plan_index (b_insts b) k) = Some (PInst fi) /\
    fused_use md f b k raw q fi.
Proof.
  intros Valid Fn At Here Raw Lower. pose proof (nth_error_In _ _ At) as Block.
  pose proof (raw_position_checked _ _ _ _ _ _ _ _ _ _ Valid Fn Block Here Raw) as Md.
  destruct (lowered_block_at _ _ _ _ _ Lower At) as (pb & ins & Plan & Label & Run & Keep).
  destruct (fused_use_at _ _ _ _ _ _ _ _ _ _ _ Md Fn Block Here Raw Run)
    as (fi & Selected & Use).
  exists pb,fi. split; [exact Plan|]. split; [exact Label|]. split; [|exact Use].
  apply Keep; [exact Selected|]. unfold fused_use in Use.
  destruct (pending_check _ _).
  - destruct Use as (c & ac & -> & _). reflexivity.
  - destruct Use as (live & fa & ac & _ & _ & -> & _). reflexivity.
Qed.

(** Two different access positions have different plan indices
    even when the instructions at those positions are equal. *)
Lemma plan_index_increases ins j k raw rest q x off need :
  skipn j ins = raw :: rest ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  j < k -> plan_index ins j < plan_index ins k.
Proof.
  intros Here Raw Before.
  assert (Kept : counted raw = true).
  { unfold counted. rewrite (raw_access_not_special _ _ Raw).
    destruct raw; try reflexivity; discriminate. }
  unfold plan_index, plan_count. revert ins j Here Before.
  induction k as [|k IH]; intros [|i ins] [|j] Here Before; try lia; try discriminate.
  - injection Here as -> _. cbn [firstn filter]. rewrite Kept. cbn [length]. lia.
  - specialize (IH ins j Here ltac:(lia)). cbn [firstn filter].
    destruct (counted i); cbn [length]; lia.
Qed.
