(** A running frame identifies the checked [[cas|compare-and-exchange]]
    in its source block. We recover the integer width from validation
    and the result's home from the allocator. We then execute the
    corresponding lines in the compiled function when the selector
    keeps the pointer calculation separate from the check. *)

From Stdlib Require Import List ZArith Bool.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Walk Runtime Single Chain.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Abi Layout Regs EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Frame Amd64Checks Amd64Access Amd64Flow Amd64IR Amd64Pair
  Amd64Lowering Amd64AllocatedHome Amd64AllocatedLoad Amd64AllocatedState
  Amd64AllocatedChoice Amd64AllocatedClasses Amd64AllocatedDestination Amd64Survives
  Amd64SelectedAccess Amd64ReachedInteger Amd64CmpXchg Amd64CmpXchgPair.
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
    machine must carry the pointer and the frame at this point.
    Only the successful path needs values for the two inputs. *)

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
  t <> CasP -> requires_separate (plan_reads pl) p side ac ->
  lower_function sy (fr_fn fr) = Some pl -> function_code_allocated sy (fr_fn fr) pl = Some code ->
  at_reached_access sy cfg pl code l side n rights al ac (fun rc lines =>
    let cx := rc_cx rc in
    let mem := c_mem cfg in
    exists loc z, key_pm_loc rc (KTmp d) = Some loc /\ integer_cas t k = Some z /\
    forall rt hs u a base c live ev nv,
      lookup p e = Some (WPtr (mkPtr a c)) ->
      frame_encodable cx -> frame_placed cx u -> allocated_pointer rc u p a base ->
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
      let data := cas_bytes_after z (bytes u) a hit nv in
      agree (access_res mem a c n rights al) (two_steps ge cfg)
        (run_flow rt hs lines u) u (failure_label_aligned cx n rights al)
        (at_code cfg l rest j out mem')
        (fun v trace => trace = [] /\ flags v ZF = hit /\ mapped v = mapped u /\
           home_written rc (set_bytes data u) v d loc val /\
           allocated_represents rc (allocated_after rc live d) out v /\
           read_at z (bytes v) a = (if hit then wrap z nv else old) /\
           (forall x, x < regs u RBP - cx_size cx \/ regs u RBP <= x ->
              bytes u x = m_bytes mem x -> bytes v x = m_bytes mem' x) /\
           forall g, g <> RAX -> g <> RCX -> g <> RDX -> outside_register g loc ->
             regs v g = regs u g)).
Proof.
  intros ge fr e test raw ac Md Main Call Ready Run Clear At Int Separate Lower Emit.
  assert (Select : Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac).
  { cbn [raw Fuse.proven_access]. unfold name_eqb. rewrite term_eqb_refl. destruct k; reflexivity. }
  destruct (reached_position md globals main args initial m fuel s0 cfg s l _ j
    Md Main Call Ready Run At) as [Fn [b [pos [Block [_ [Here _]]]]]].
  assert (Member : In raw (b_insts b)).
  { rewrite <- (firstn_skipn pos (b_insts b)). apply in_or_app. right.
    rewrite Here. right. now left. }
  destruct (validated_cas_width _ _ _ _ _ _ _ _ _ (proj1 Md) Fn Block Member Int) as [K [z Width]].
  refine (reached_separate md globals main args initial m fuel s0 cfg s l rest j
    p q earlier side n rights al raw ac (Validate.XCas t) Write sy pl code _
    Md Main Call Ready Run Clear At _ Select eq_refl eq_refl Separate Lower Emit _).
  - destruct k; reflexivity.
  - intros rc i Context _ Slots N Cover Inputs cx mem.
    destruct (selected_integer_destination _ _ _ _ _ _ _ _ _ _ (proj1 Md) Fn Lower
                Context Block Member K) as [_ [loc [Home Class]]].
    exists loc, z. split; [exact Home|]. split; [exact Width|].
    intros rt hs u a base c live ev nv Ptr E F P Heap e' Good.
    destruct (Inputs u a base c Ptr Heap) as [Env Operand].
    refine (Amd64ReachedInteger.current_pair ge cfg l rest j p q earlier side n rights al
      raw ac rt hs rc i u _ _ _ _ _ Clear At N Select eq_refl _).
    refine (allocated_cas_pair ge cfg l rest j e mem p q earlier side d rt hs rc i u
      a base c live loc t k z expect new ev nv n rights al Width N Cover Env Slots E F P Operand _).
    intro Pass. destruct (Good Pass) as [Rep [X [Y [V New]]]].
    exact (conj Rep (conj X (conj Y (conj V (conj New (conj Home Class)))))).
Qed.
