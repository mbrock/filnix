(** A raw access in the final IR names a proof. We recover the
    pointer that proof denotes, together with permission for the
    actual address, width, rights and alignment. The result applies
    even when the compiler has removed the adjacent [[check]].

    We start in a frame with no deferred trap. When an earlier
    [[check_ahead]] failed, the IR can keep executing instructions
    that native code has already skipped. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Validate
  Runtime Machine Identity Coverage Evidence Walk Steps Invariant Single Persistence Chain.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile Amd64Lowering
  Amd64Survives Amd64ProofSources Amd64ProofMaps Amd64ProofPrefix
  Amd64ReusedEvidence Amd64ReusedPlan Amd64ReusePosition Amd64ReuseCursor
  Amd64ReuseReach Amd64AllocatedChoice Amd64ReachedInteger Amd64Compiled.
From Backend Require Fuse PizlonateSoundness.
Import ListNotations.
Import InterpHull.P.I.
Import InterpHull.P.I.RM.
Local Open Scope list_scope.

(** ## The access that follows a check

    The interpreter has just bound a proof in the frame. The
    validator supplied a range for that proof. The actual
    operation may need only part of the range. *)

Definition raw_permission ge fr m q x off need v pp :=
  lookup q (fr_env fr) = Some (WPtr pp) /\
  value_x ge (fr_env fr) P v = Some (WPtr pp) /\
  let a := raw_address (ptr_addr pp) off in
  access_res m a (ptr_cap pp) (fst (access_size_align x)) need
    (snd (access_size_align x)) = Some ok.

Lemma paired_permission ge fr m i q x off need after :
  objects_fit (m_regions m) -> raw_access i = Some (q,x,off,need) ->
  pair_claim ge m fr i after ->
  exists v pp, raw_permission ge fr m q x off need v pp.
Proof.
  intros Fit Raw [[fa [pre [[Cover|TouchOnly] [_ Holds]]]]|[_ [r [n [args [p [Call _]]]]]]].
  - destruct (Holds fa (or_introl eq_refl)) as [pp [Q [Pointer Passed]]].
    destruct (covered_access_checked _ _ _ _ _ _ _ _ Fit Cover Passed)
      as [y [delta [rights [Use Permit]]]].
    rewrite Raw in Use. injection Use as -> -> -> ->.
    exists (f_p fa),pp. exact (conj Q (conj Pointer Permit)).
  - subst i. discriminate.
  - subst i. discriminate.
Qed.

Lemma checked_at_raw md globals main args initial m fuel s0 cfg s
    l i rest j q x off need :
  let ge := mkGenv md globals InterpRuntime.free in
  In (IFunc main) md -> call_frame main args = Some initial ->
  mreachable ge (mkConfig initial [] m fuel,s0) (cfg,s) ->
  fr_at (c_frame cfg) = Exec l (i :: rest) j ->
  raw_access i = Some (q,x,off,need) -> module_checked md = true.
Proof.
  intros ge Main Call Run At Raw.
  destruct (module_checked md) eqn:Flag; [reflexivity|].
  assert (Start : PizlonateSoundness.plain_config md (mkConfig initial [] m fuel)).
  { split; [exact (PizlonateSoundness.plain_call_frame _ _ _ _ Main Call)|constructor]. }
  destruct (PizlonateSoundness.InterpPizlonateSound.plain_mreachable ge md
    (mkConfig initial [] m fuel,s0) (cfg,s)
    eq_refl Flag Start (Amd64Compiled.sound_run _ _ _ Run)) as [[_ [_ Plain]] _].
  cbn [fst] in Plain. rewrite At in Plain. apply Forall_inv in Plain.
  destruct i as [d cls op vs| | | | | | | | | | ]; try discriminate.
  destruct op; discriminate.
Qed.

(** ## The access that reuses a proof

    Fusion replaces a proof operand with the value it certifies.
    We recover that value from the live fact and follow it to the
    selected instruction. This also covers a pointer operand that
    is not a temporary. *)

Definition reuse_plan_at pl b i q v :=
  exists pb ac, In pb (pl_blocks pl) /\ pb_label pb = b_label b /\
    In (PInst (FReused ac)) (pb_insts pb) /\
    Fuse.proven_access Fuse.Heap i q (AtValue v) = Some ac.

Definition reused_lines f pl code b i q v :=
  exists eb idx ac rc pre post,
    In eb (allocated_blocks pl) /\ eb_label eb = b_label b /\
    In (EPlain idx (PInst (FReused ac))) (eb_insts eb) /\
    Fuse.proven_access Fuse.Heap i q (AtValue v) = Some ac /\
    accepted_homes f pl rc /\
    code = pre ++ reinst_lines rc (b_label b) (EPlain idx (PInst (FReused ac))) ++ post.

Lemma reuse_plan_from_fact ge md fr m b k entry i rest live after q x off need fa :
  let f := fr_fn fr in
  checked_module md -> In (IFunc f) md -> In b (fn_blocks f) ->
  is_reachable (fn_doms f) (b_label b) = true ->
  scope_plain ge fr m -> point_site f (fr_at fr) = Some (b_label b,k) ->
  facts_hold ge m (fr_env fr) live -> facts_dominate f (b_label b) k live ->
  sourced f entry ->
  validation_prefix (fn_src md f) (b_insts b) entry (i :: rest) live ->
  raw_access i = Some (q,x,off,need) ->
  checked_inst_rest (fn_src md f) i rest live = Some (rest,after) ->
  fact_of q live = Some fa ->
  forall sy pl, lower_function sy f = Some pl -> reuse_plan_at pl b i q (f_p fa).
Proof.
  intros f Md Fn Block Reach Scope Site Live Dom Source Prefix Raw Valid Fact sy pl Lower.
  destruct (lowered_block _ _ _ _ Lower Block)
    as [fis [pb [Built [InPlan [Label Keep]]]]].
  destruct (compiled_reuse ge md fr m b k entry i rest live rest after fis q x off need
    Md Fn Block Reach Scope Site Live Dom Source Prefix Raw Valid Built)
    as [pr [acc [v [ac [pp [_ [Access [_ [Tail [_ [_ [_ [fb [Found Eq]]]]]]]]]]]]]].
  rewrite Fact in Found. injection Found as <-. subst v.
  assert (Kept : In (PInst (FReused ac)) (pb_insts pb)).
  { apply Keep; [|reflexivity]. exact (fused_member _ _ _ _ _ _ Tail (or_introl eq_refl)). }
  exists pb,ac. exact (conj InPlan (conj Label (conj Kept Access))).
Qed.

Lemma reuse_plan_lines sy f pl code b i q v :
  reuse_plan_at pl b i q v -> lower_function sy f = Some pl ->
  function_code_allocated sy f pl = Some code -> reused_lines f pl code b i q v.
Proof.
  intros (pb & ac & InPlan & Label & Kept & Access) Lower Emit.
  set (reads := plan_read_counts_acc (pl_blocks pl) nm_empty).
  destruct (kept_reused_instruction reads pb ac Kept) as [idx [Name Here]].
  pose proof (selected_block_in _ _ InPlan) as Selected.
  destruct (accepted_instruction _ _ _ _ _ _ Lower Emit Selected Here)
    as [rc [pre [post [Lines [Homes _]]]]].
  exists (build_eblock reads pb),idx,ac,rc,pre,post. split; [exact Selected|].
  split; [exact (eq_trans Name Label)|]. split; [exact Here|].
  split; [exact Access|]. split; [exact Homes|].
  fold reads in Lines. now rewrite Name, Label in Lines.
Qed.

(** ## The evidence at every raw access

    We recover the index of the instruction from the frame.
    At this index the validator either has a pending check or
    has recorded a live fact that permits reuse. In both cases
    we get positive permission to perform the access. *)

Definition authorized_position ge md fr m b k i q x off need :=
  exists v pp, raw_permission ge fr m q x off need v pp /\
    match pending_check (b_insts b) k with
    | Some test => exists live after rest,
        position_facts md (fr_fn fr) b k = Some (live,Some test) /\
        skipn k (b_insts b) = i :: rest /\
        checked_inst_rest (fn_src md (fr_fn fr)) test (i :: rest) live = Some (rest,after)
    | None =>
        reuse_evidence m pp i q /\
        (forall sy pl, lower_function sy (fr_fn fr) = Some pl -> reuse_plan_at pl b i q v) /\
        forall sy pl code, lower_function sy (fr_fn fr) = Some pl ->
          function_code_allocated sy (fr_fn fr) pl = Some code ->
          reused_lines (fr_fn fr) pl code b i q v
    end.

Lemma cursor_permission ge md fr m b k i rest q x off need :
  let f := fr_fn fr in
  checked_module md -> running ge md m fr -> frame_cursor ge md fr m ->
  fr_doomed fr = None -> fr_at fr = Exec (b_label b) (i :: rest) (b_jump b) ->
  In b (fn_blocks f) -> skipn k (b_insts b) = i :: rest ->
  objects_fit (m_regions m) -> raw_access i = Some (q,x,off,need) ->
  authorized_position ge md fr m b k i q x off need.
Proof.
  intros f Md [Shape [Doomed|Scope]] Cursor Clear At Block Here Fit Raw; [contradiction|].
  destruct (shaped_exec _ _ _ _ _ Shape At) as [Fn [Reach _]].
  pose proof (member_block _ _ _ Md Fn Block) as Found.
  destruct (skipn_cons _ _ _ _ _ Here) as [_ [_ Bound]].
  pose proof (cursor_at _ _ _ _ _ _ _ _ Cursor Clear At Found Here ltac:(lia)) as Holds.
  unfold authorized_position.
  destruct (pending_check (b_insts b) k) as [test|] eqn:Pending.
  - destruct (paired_position _ _ _ _ _ _ _ Md Fn Block Here Pending)
      as [entry [live [after [_ [Index [_ [Valid _]]]]]]].
    rewrite Index in Holds. destruct Holds as [access [tail [out [Eq [_ Claim]]]]].
    injection Eq as <- <-.
    destruct (paired_permission _ _ _ _ _ _ _ _ _ Fit Raw Claim) as [v [pp Permit]].
    exists v,pp. split; [exact Permit|].
    exists live,after,rest. exact (conj Index (conj Here Valid)).
  - destruct (validated_position _ _ _ _ _ _ Md Fn Block Here)
      as [entry [live [out [_ [Index [Source [Prefix [Dom Walk]]]]]]]].
    rewrite Pending in Index, Prefix, Walk. rewrite Index in Holds.
    cbn [step_tail] in Prefix, Walk.
    destruct (walks_cons _ _ _ _ _ Walk) as [tail [after [Valid _]]].
    pose proof Valid as Generic.
    rewrite checked_inst_rest_generic in Generic by exact (raw_access_not_special _ _ Raw).
    destruct (generic_rest_shape _ _ _ _ _ _ Generic) as [-> _].
    assert (Point : point_site f (fr_at fr) = Some (b_label b,Z.of_nat k)).
    { rewrite At, <- Here. apply point_site_exec; [exact Found|lia]. }
    pose proof (scope_plain_of _ _ _ Scope) as Plain.
    destruct (validated_reuse ge md fr m (b_label b) (Z.of_nat k) i rest live rest after q x off need
      Md Fn Reach Plain Point Holds (Dom Reach) Raw Valid)
      as [fa [pp [Fact [Q [Pointer Evidence]]]]].
    exists (f_p fa),pp. split.
    + exact (conj Q (conj Pointer (reused_access_ok _ _ _ _ _ _ _ Fit Raw Evidence))).
    + split; [exact Evidence|].
      pose proof (reuse_plan_from_fact ge md fr m b (Z.of_nat k) entry i rest live after q x off need fa
        Md Fn Block Reach Plain Point Holds (Dom Reach) Source Prefix Raw Valid Fact) as Plan.
      split; [exact Plan|]. intros sy pl code Lower Emit.
      exact (reuse_plan_lines _ _ _ _ _ _ _ _ (Plan sy pl Lower) Lower Emit).
Qed.

Theorem reached_raw_permission md globals main args initial m fuel s0 cfg s l i rest j q x off need :
  let ge := mkGenv md globals InterpRuntime.free in
  let fr := c_frame cfg in
  let f := fr_fn fr in
  valid md = Some true -> In (IFunc main) md -> call_frame main args = Some initial ->
  InterpRuntime.ready s0 m -> mreachable ge (mkConfig initial [] m fuel,s0) (cfg,s) ->
  fr_doomed fr = None -> fr_at fr = Exec l (i :: rest) j ->
  raw_access i = Some (q,x,off,need) ->
  checked_module md /\ In (IFunc f) md /\
  exists b k, In b (fn_blocks f) /\ b_label b = l /\
    skipn k (b_insts b) = i :: rest /\ b_jump b = j /\
    authorized_position ge md fr (c_mem cfg) b k i q x off need.
Proof.
  intros ge fr f Valid Main Call Ready Run Clear At Raw.
  assert (Md : checked_module md).
  { split; [exact Valid|].
    exact (checked_at_raw md globals main args initial m fuel s0 cfg s
      l i rest j q x off need Main Call Run At Raw). }
  destruct (reached_position md globals main args initial m fuel s0 cfg s l _ j
    Md Main Call Ready Run At) as [Fn [b [k [Block [Label [Here Jump]]]]]].
  pose proof (run_cursor ge md _ _ _ _ _ _ _ Md eq_refl eq_refl Main Call Ready Run) as Cursor.
  destruct (InterpHull.S.run_sinv ge md _ _ _ _ _ _ _ Md eq_refl eq_refl Main Call Ready
    (InterpHull.mreachable_same _ _ _ Run)) as [Active _].
  split; [exact Md|]. split; [exact Fn|]. exists b,k.
  split; [exact Block|]. split; [exact Label|]. split; [exact Here|]. split; [exact Jump|].
  rewrite <- Label, <- Jump in At.
  exact (cursor_permission _ _ _ _ _ _ _ _ _ _ _ _ Md Active Cursor Clear At Block Here
    (mreachable_objects_fit ge _ _ eq_refl Run Ready) Raw).
Qed.
