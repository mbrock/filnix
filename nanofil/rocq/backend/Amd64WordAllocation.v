(** We prove that a word function that reaches
    instruction selection receives an accepted
    register map. The hypotheses constrain only
    the IR, the graph size and the result of the
    earlier lowering pass. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Validate
  Evidence Walk Sites Single Invariant.
From Nanofil Require Dominance.
From Backend Require Import Plan Abi Regs RegsProof Amd64ProofSources Amd64ProofPrefix
  Amd64Lowering Amd64AllocatedClasses Amd64EmitAllocation Amd64EmitLiveness Amd64WordSubset
  Amd64Machine Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditAccess
  Amd64AuditWriteAccess Amd64NativeReusePolicy Amd64ReusedEvidence Amd64ProofMaps Amd64Checks
  Layout EmitInst Emit Amd64Survives Amd64AllocatedCollision Amd64WordEvidence Amd64EmitKinds
  Amd64WordSelection Amd64EmitEdges Amd64EmitScope Amd64EmitReads Amd64EmitSupply
  RegsLiveTotal Amd64WordReads Amd64WordCompiler Amd64WordRecognize Amd64WordProduce
  Amd64StaticUsesLines Amd64EmitListing Amd64AuditInterface Amd64AuditSafety.
From Backend Require Import Amd64EmitLimitUses.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma word_jump_reads md f p b :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  In b (fn_blocks f) -> supported_jump (b_jump b) ->
  let j := EJumpPlain (lower_jump (fn_ret f) Registers (b_jump b)) in
  ejump_targets j = jump_targets (b_jump b) /\
  (reachable_block f b -> forall n, In n (ejump_uses j) -> seen f b (b_insts b) n).
Proof.
  intros Valid Fn Sub Member Supported.
  destruct (b_jump b) as [t|v yes no|v| | |] eqn:Jump; try contradiction.
  all: try solve [split; [reflexivity|intros Reach n Use; contradiction]].
  - pose proof (scalar_branch _ _ _ _ _ _ Valid Fn Member Jump) as Value.
    split; [reflexivity|]. destruct v as [x| |]; try contradiction.
    intros Reach n [<-|[]]. apply (before_jump _ _ _ _ Valid Fn Member Reach).
    + rewrite Jump. now left.
    + exact (scalar_data _ _ _ Valid Fn Value).
  - destruct (scalar_return _ _ _ _ _ Valid Fn Sub Member Jump) as (k & Ret & _ & Value).
    rewrite Ret. split; [reflexivity|]. destruct v as [x| |]; try contradiction.
    intros Reach n [<-|[]]. apply (before_jump _ _ _ _ Valid Fn Member Reach).
    + rewrite Jump. now left.
    + exact (scalar_data _ _ _ Valid Fn Value).
Qed.

Lemma word_jump_inputs r j :
  word_return r ->
  ejump_uses (EJumpPlain (lower_jump r Registers j)) = jump_uses j.
Proof. intros [->|[->| ->]]; destruct j; reflexivity. Qed.

Lemma word_selected_reads md f p sy payload fs reads tm b pb :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  Fuse.fused_blocks (fn_params f) (fn_blocks f) = Some fs ->
  In b (fn_blocks f) -> block_lowered sy f Registers payload (auxiliary_reads fs) b pb ->
  lowers_reads (still_read fs) f tm b (build_eblock reads pb).
Proof.
  intros Valid Fn Sub Built Member [Label [Phis [Jump [ins [Fused Lower]]]]].
  pose proof (proj2 (proj2 Sub)) as Blocks.
  apply Forall_forall with (x := b) in Blocks; [|exact Member].
  destruct Blocks as [Empty [All Supported]].
  destruct (fused_word_rules _ _ _ _ _ RCX RDX Valid Fn Sub Member Fused)
    as (out & _ & Rules).
  pose proof (fused_member_block _ _ _ _ Built Member Fused) as Block.
  pose proof (fused_limits _ _ _ Valid Fn Built) as Absent.
  destruct (plan_words _ _ _ _ _ _ _ _ _ _ _ Absent Rules Lower) as [Plan Planned].
  rewrite (word_block_selected _ _ _ _ _ _ _ _ _ Planned eq_refl).
  rewrite Jump, Phis, Label.
  destruct (word_jump_reads _ _ _ _ Valid Fn Sub Member Supported) as [Targets Uses].
  constructor; cbn [eb_label eb_phis eb_jump eb_insts].
  - reflexivity.
  - exact Empty.
  - exact Empty.
  - rewrite Targets. apply incl_refl.
  - intro Reach. split.
    + intros n Use. split; [|exact (Uses Reach n Use)].
      apply in_flat_map. eexists. split; [exact Block|]. apply in_or_app. left.
      change (In n (ejump_uses (EJumpPlain (lower_jump (fn_ret f) Registers (b_jump b))))) in Use.
      rewrite (word_jump_inputs _ _ (proj1 (proj2 Sub))) in Use. exact Use.
    + rewrite Plan.
      exact (fused_reads _ _ _ _ _ _ _ tm _ [] _ _ _ [] _ 0 _ _ Valid Fn Sub Member Reach
        eq_refl All Fused Rules Block (incl_refl _)).
Qed.


Lemma word_read_pairs md f p sy pl tm :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  lower_function sy f = Some pl ->
  exists fs, Forall2 (lowers_reads (still_read fs) f tm) (fn_blocks f) (allocated_blocks pl).
Proof.
  intros Valid Fn Sub Lower.
  destruct (lowering_source _ _ _ Lower) as (payload & fs & Built & Protocol & Pairs).
  exists fs.
  rewrite (proj1 (word_plan _ _ _ _ _ Valid Fn Sub Lower)) in Pairs.
  rewrite allocated_blocks_map. set (reads := plan_read_counts_acc _ _).
  enough (forall bs pbs, Forall2 (block_lowered sy f Registers payload (auxiliary_reads fs)) bs pbs ->
    incl bs (fn_blocks f) -> Forall2 (lowers_reads (still_read fs) f tm) bs (map (build_eblock reads) pbs))
    as All by (apply All; [exact Pairs|apply incl_refl]).
  intros bs pbs Walk. induction Walk as [|b pb bs pbs Head Tail IH]; intro Part; [constructor|].
  constructor.
  - exact (word_selected_reads _ _ _ _ _ _ _ _ _ _ Valid Fn Sub Built (Part _ (or_introl eq_refl)) Head).
  - apply IH. intros x Member. apply Part. now right.
Qed.

Theorem word_allocation md f p sy pl tm cm ns count :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  within_rounds (fn_blocks f) -> lower_function sy f = Some pl ->
  numbering f = (tm,cm,ns,count) ->
  exists rm, choose_registers f pl tm cm = Some rm /\
    valid_alloc cm (parameters f tm) (numbered_blocks pl tm) rm = true.
Proof.
  intros Valid Fn Sub Small Lower Numbers. unfold choose_registers, function_registers.
  rewrite (proj1 (supported_convention _ _ Sub)).
  destruct (word_read_pairs _ _ _ _ _ tm Valid Fn Sub Lower) as [fs Pairs].
  exact (lowered_allocation _ _ _ _ _ _ _ _ _ _ Valid Fn Small
    (proj2 (proj2 (supported_convention _ _ Sub))) Lower Numbers Pairs).
Qed.


(** ## Producing a checked listing

    Once the backend has made a plan, we obtain
    both the register assignment and the listing.
    The same run produces an interface and a table
    that the independent checker accepts. *)

Definition emitted_safely md sy f pl :=
  exists tm cm ns count rm rc e,
    numbering f = (tm,cm,ns,count) /\
    choose_registers f pl tm cm = Some rm /\
    valid_alloc cm (parameters f tm) (numbered_blocks pl tm) rm = true /\
    allocated_context sy f pl = Some rc /\
    function_code_allocated sy f pl = Some (listing e) /\
    item_code_allocated sy (IFunc f) = Some (listing e) /\
    explain md sy f = Some e /\
    function_interface sy f = Some (convention e) /\
    accepts e = true /\
    safe_entry sy f (convention e) (listing e).

Theorem planned_words_safe md f sy pl :
  valid md = Some true -> In (IFunc f) md -> supported_native f ->
  within_rounds (fn_blocks f) -> lower_function sy f = Some pl -> emitted_safely md sy f pl.
Proof.
  intros Valid Fn Shape Small Lower. pose proof (proj2 (native_word_spec f) Shape) as Test.
  destruct Shape as [Fits [p Sub]].
  destruct (numbering f) as [[[tm cm] ns] count] eqn:Numbers.
  destruct (word_allocation _ _ _ _ _ _ _ _ _ Valid Fn Sub Small Lower Numbers)
    as (rm & Choice & Pass).
  set (rc := chosen_context sy f pl cm ns rm).
  assert (Built : allocated_context sy f pl = Some rc).
  { rewrite explained_context, Numbers, Choice. reflexivity. }
  set (e := explain_map md sy f p pl tm cm ns rm).
  assert (Produced : explain md sy f = Some e).
  { unfold explain. rewrite Test, Lower. unfold explain_plan. rewrite Numbers, Choice.
    destruct (proj1 Sub) as (tail & -> & _); reflexivity. }
  destruct (explain_checked _ _ _ _ Valid Fn Produced) as (Emit & Spec & PassTable).
  exists tm,cm,ns,count,rm,rc,e.
  split; [exact Numbers|]. split; [exact Choice|]. split; [exact Pass|]. split; [exact Built|].
  split; [now rewrite allocation_listing, Built|].
  split; [exact Emit|]. split; [exact Produced|]. split; [exact Spec|]. split; [exact PassTable|].
  exact (entry_permissions _ _ _ _ Spec (Amd64AuditArrival.arrival_table_sound _ _ _ _ _ PassTable)).
Qed.
