(** A running frame identifies the checked [[cas|compare-and-exchange]]
    in its source block. We recover the integer width from validation
    and the result's home from the allocator. We then execute the
    corresponding lines in the compiled function. The machine
    either reloads the checked pointer or computes its address
    from the inputs of a fused pointer calculation. *)

From Stdlib Require Import List ZArith Bool.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Walk Runtime Single Chain.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Abi Layout Regs EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Frame Amd64Checks Amd64Access Amd64Flow Amd64IR Amd64Pair
  Amd64Lowering Amd64AllocatedHome Amd64AllocatedLoad Amd64AllocatedState
  Amd64AllocatedChoice Amd64AllocatedClasses Amd64AllocatedDestination Amd64Survives
  Amd64SelectedAccess Amd64CheckedSlice Amd64HalfReach Amd64ReachedInteger
  Amd64Guarded Amd64FlightGuard Amd64CmpXchg Amd64CmpXchgPair Amd64CmpXchgFlight.
From Backend Require Fuse.
Import ListNotations.
Import InterpHull.P.I.RM.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The destination class

    Validation requires a consistent class for each name in the
    function. The allocator numbers that name once. The class table
    and the choice of a register or spill slot use the same number. *)

Lemma selected_integer_destination md sy f pl rc b d k op args :
  Validate.valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl -> context_selection sy f pl rc ->
  In b (fn_blocks f) -> In (Let d k op args) (b_insts b) -> int_class k = true ->
  nm_find d (rc_class rc) = Some k /\
  exists loc, key_pm_loc rc (KTmp d) = Some loc /\ (temp_is_w rc d = true -> k = W).
Proof.
  intros Valid Fn Lower Context Block Inst K.
  assert (Def : In (d,k) (Validate.temp_defs f)).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [exact Block|].
    apply in_or_app. right. apply in_flat_map. exists (Let d k op args).
    split; [exact Inst|now left]. }
  assert (Value : Validate.proof_class k = false) by (destruct k; now try discriminate).
  pose proof (validated_value_index _ _ _ _ Valid Fn Def Value) as Number.
  pose proof (function_numbered f) as Numbered.
  pose proof (selected_homes _ _ _ _ Lower Context) as Homes.
  unfold accepted_homes in Homes. unfold context_selection in Context.
  destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct Number as [i [_ [Name [Typed Class]]]]. destruct Numbered as [_ [Unique _]].
  destruct Homes as [rm [_ Words]]. destruct Context as [chosen [_ Choice]].
  assert (Found : nm_find d (rc_class rc) = Some k).
  { rewrite Choice. exact (Amd64AllocatedDestination.chosen_class _ _ _ _ _ _ _ Unique Name Class). }
  split; [exact Found|]. eexists. split.
  - exact (value_home _ _ _ _ _ _ Words Typed Name).
  - unfold temp_is_w. rewrite Found. destruct k; congruence.
Qed.

Lemma validated_cas_width md f b d k t q expect new :
  Validate.valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) ->
  In (Let d k (RawCas t 0) [Tmp q; expect; new]) (b_insts b) -> t <> CasP ->
  int_class k = true /\ exists z, integer_cas t k = Some z.
Proof.
  intros Valid Fn Block Inst Int.
  pose proof (validated_inst _ _ _ _ Valid Fn Block Inst) as Good.
  destruct t as [| |[]], k; try contradiction; try discriminate Good.
  all: split; [reflexivity|eexists; reflexivity].
Qed.

(** ## Execution at the reached site

    We compare the next two interpreter steps with the exact
    instruction sequence inside the allocated function. The
    interpreter has already computed the address. For a reload
    or a fused copy, addition or subtraction, [setup_inputs]
    describes the homes the machine needs to obtain that address.
    Other expressions can supply the effect of their setup directly. *)

Theorem reached_integer_cas md globals main args initial m fuel s0 cfg s l rest j
    p q earlier side n rights al d t k expect new sy pl code :
  let ge := mkGenv md globals InterpRuntime.free in
  let fr := c_frame cfg in
  let e := fr_env fr in
  let test := aligned_test p q earlier side n rights al in
  let raw := Let d k (RawCas t 0) [Tmp q; expect; new] in
  let ac := ACas d k t 0 (AtValue (Tmp p)) expect new in
  checked_module md -> In (IFunc main) md -> call_frame main args = Some initial ->
  InterpRuntime.ready s0 m -> mreachable ge (mkConfig initial [] m fuel,s0) (cfg,s) ->
  fr_doomed fr = None -> fr_at fr = Exec l (test :: raw :: rest) j ->
  t <> CasP ->
  lower_function sy (fr_fn fr) = Some pl -> function_code_allocated sy (fr_fn fr) pl = Some code ->
  exists b, In b (fn_blocks (fr_fn fr)) /\ b_label b = l /\
  at_access sy (fr_fn fr) pl code b side n rights al ac (fun rc ei lines =>
    let cx := rc_cx rc in
    let mem := c_mem cfg in
    exists loc z setup, key_pm_loc rc (KTmp d) = Some loc /\ integer_cas t k = Some z /\
    lines = (setup ++ guard_lines cx side n rights al) ++ rraw_cas rc t k d expect new /\
    forall rt hs u a base c live ev nv,
      lookup p e = Some (WPtr (mkPtr a c)) ->
      frame_encodable cx -> frame_placed cx u ->
      (setup_inputs rc u p ei a base \/ setup_run rt hs setup u a base) ->
      heap_operand cx u mem a n base c None ->
      let e' := put q (WPtr (mkPtr a c)) e in
      (access_res mem a c n rights al = Some ok ->
        allocated_represents rc live e u /\ operand_live live expect /\ operand_live live new /\
        value_x ge e' k expect = Some (WInt ev) /\ value_x ge e' k new = Some (WInt nv)) ->
      let size := Z.of_nat (size_bytes z) in
      let old := load_bytes mem a size in
      let hit := old =? wrap z ev in
      let val := cas_value t k old in
      let out := put d (WInt val) e' in
      let mem' := if hit then store_bytes mem a size nv else mem in
      agree (access_res mem a c n rights al) (two_steps ge cfg)
        (run_flow rt hs lines u) u (failure_label_aligned cx n rights al)
        (at_code cfg l rest j out mem')
        (cas_observation rc live u mem d loc z a nv old hit val out mem')).
Proof.
  intros ge fr e test raw ac Md Main Call Ready Run Clear At Int Lower Emit.
  assert (Select : Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac).
  { cbn [raw Fuse.proven_access]. unfold name_eqb. rewrite term_eqb_refl. destruct k; reflexivity. }
  destruct (reached_position md globals main args initial m fuel s0 cfg s l _ j
    Md Main Call Ready Run At) as [Fn [b [pos [Block [Label [Here _]]]]]].
  assert (Member : In raw (b_insts b)).
  { rewrite <- (firstn_skipn pos (b_insts b)). apply in_or_app. right.
    rewrite Here. right. now left. }
  destruct (validated_cas_width _ _ _ _ _ _ _ _ _ (proj1 Md) Fn Block Member Int) as [K [z Width]].
  exists b. split; [exact Block|]. split; [exact Label|].
  refine (proj2 (proj2 (checked_slice sy md (fr_fn fr) pl code b pos raw rest p q earlier
    side n rights al ac (Validate.XCas t) Write _ Md Fn Block Here _ Select eq_refl Lower Emit _))).
  - destruct k; reflexivity.
  - intros rc body ei Context Slots _ N Cover Choice cx mem. rewrite Label.
    destruct (selected_setup rc l _ _ _ p side n rights al ac eq_refl Choice)
      as [setup [i [Lines Setup]]].
    destruct (selected_integer_destination _ _ _ _ _ _ _ _ _ _ (proj1 Md) Fn Lower
                Context Block Member K) as [_ [loc [Home Class]]].
    exists loc, z, setup. split; [exact Home|]. split; [exact Width|]. split; [exact Lines|].
    intros rt hs u a base c live ev nv Ptr E F P Heap e' Good.
    destruct (reached_test_inputs md globals main args initial m fuel s0 cfg s l p q earlier
      side n rights al (raw :: rest) j a c cx u base Md Main Call Ready Run Clear At Ptr Heap)
      as [Env Operand].
    assert (Go : setup_run rt hs setup u a base).
    { destruct P as [Homes|Direct]; [exact (Setup rt hs u a base Slots E F Homes)|exact Direct]. }
    rewrite Lines.
    pose proof (setup_cas_correct ge cfg l rest j e mem p q earlier side d rt hs rc setup u
      a base c live loc t k z expect new ev nv n rights al Width N Cover Env Slots E F Go Operand)
      as Agree.
    cbv zeta in Agree. fold test raw in Agree. unfold mem, e, fr in Agree.
    rewrite (current_code cfg _ _ _ Clear At) in Agree. apply Agree.
    intro Pass. destruct (Good Pass) as [Rep [X [Y [V New]]]].
    exact (conj Rep (conj X (conj Y (conj V (conj New (conj Home Class)))))).
Qed.
