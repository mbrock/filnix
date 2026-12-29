(** Does an emitted access require permission to enter its raw
    instructions? We start at a [[check]] and its access in an
    execution of validated IR. We locate the check in the allocated
    function and follow its branches. The machine can reach the
    raw instructions only with permission for their operand.

    How far back do we follow the machine? We start at the check,
    where we assume that the pointer words and object header match
    the IR. We do not prove that match throughout the program.
    We cover full checks and [[half_check|half checks]], even when
    the allocator combines a check with a pointer calculation.

    We follow IR executions in the interpreter's runtime, which never
    reuses an address. The [GIMSO] theorem in Gimso.v allows the heap
    allocator to reuse addresses. *)

From Stdlib Require Import List ZArith Bool.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Walk
  Runtime Single Chain.
From Nanofil Require Validate.
From Backend Require Import Text Asm Plan Abi Layout Regs EmitInst Amd64Word Amd64Machine
  Amd64Frame Amd64Checks Amd64Access Amd64Flow Amd64IR Amd64Pair Amd64Covering
  Amd64ReusedCheck Amd64ProofMaps Amd64ProofPrefix Amd64ReusedPlan Amd64CheckedPlan
  Amd64AllocatedHome Amd64AllocatedCheck Amd64Survives Amd64SelectedAccess
  Amd64CheckedSlice Amd64HalfReach Amd64ReachedInteger Amd64Guarded.
From Backend Require Fuse.
Import ListNotations.
Import InterpHull.P.I.RM.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Recovering the raw access

    A source position identifies the operation and its permission
    requirements. Successful lowering tells us which access the
    [[fusion]] pass actually selected and which address it uses. *)

Local Lemma selected_place raw q p ac :
  Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac ->
  access_place ac = AtValue (Tmp p).
Proof.
  unfold Fuse.proven_access.
  repeat match goal with
  | |- (match ?t with _ => _ end) = _ -> _ => destruct t; try discriminate
  end; intros Found; injection Found as <-; reflexivity.
Qed.

Lemma lowered_access sy md f pl b k raw rest p q earlier side n rights al x need :
  let test := aligned_test p q earlier side n rights al in
  checked_module md -> In (IFunc f) md -> In b (fn_blocks f) ->
  skipn k (b_insts b) = test :: raw :: rest ->
  Validate.raw_access raw = Some (q,x,0,need) ->
  lower_function sy f = Some pl ->
  exists ac, Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac /\
    Fuse.access_offset ac = 0 /\ access_place ac = AtValue (Tmp p).
Proof.
  intros test Md Fn Block Here Raw Lower.
  destruct (paired_prefix md f b k test raw rest Md Fn Block Here
      ltac:(destruct side; reflexivity)) as [entry [live [out [Sources [Prefix Valid]]]]].
  destruct (lowered_block _ _ _ _ Lower Block) as [code [pb [Run _]]].
  destruct (matching_prefix _ _ _ _ _ _ _ Block Sources Run Prefix)
    as [_ [_ [pr [acc [_ [Emit _]]]]]].
  assert (Prep : Fuse.prepared_insts (raw :: rest) = raw :: Fuse.prepared_insts rest).
  { rewrite prepared_cons.
    destruct raw as [d t o args| | | | | | | | | | ]; try reflexivity; try discriminate.
    destruct t; try reflexivity. destruct o; try reflexivity; discriminate. }
  assert (Normal : prepare_check test = test) by (destruct side; reflexivity).
  rewrite prepared_cons, Prep, Normal in Emit.
  change (location test) with false in Emit. cbn beta iota in Emit.
  rewrite fused_cons in Emit. unfold test in Emit. rewrite select_check in Emit.
  destruct (Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p))) as [ac|] eqn:Select.
  - exists ac. split; [reflexivity|]. split; [|exact (selected_place _ _ _ _ Select)].
    destruct (Z.eqb (Fuse.access_offset ac) 0) eqn:Zero; [now apply Z.eqb_eq|].
    destruct side; cbn [Fuse.fused_inst aligned_test] in Emit;
      rewrite Select, Zero, andb_false_r in Emit; discriminate.
  - destruct side; cbn [Fuse.fused_inst aligned_test] in Emit; rewrite Select in Emit; discriminate.
Qed.

(** Both forms of the allocated instruction end in the same
    check and raw access. The earlier moves can depend on the
    register assignment and on the pointer calculation. *)
Lemma chosen_guard rc b reads body ei p side n rights al ac :
  access_place ac = AtValue (Tmp p) ->
  access_choice reads body (aligned_check side n rights al) ac ei ->
  exists setup i, reinst_lines rc b ei = setup ++
    guard_lines (rc_cx rc) side n rights al ++ rraw_access rc b (decimal i) ac.
Proof.
  intros Place Choice.
  destruct Choice as [i|i d o args lower size r align before after Pair Full Ptr Call Once].
  - exists (rflight_load rc (Tmp p)), i.
    rewrite (allocated_access_lines _ _ _ _ _ _ _ _ _ Place).
    unfold allocated_prefix, guard_lines. now rewrite app_assoc.
  - destruct side; [discriminate|]. injection Full as -> -> ->.
    cbn [reinst_lines]. rewrite app_assoc. eexists. exists (i+1). reflexivity.
Qed.

(** ## Relating the two decisions

    Why can the machine skip a comparison? Earlier steps establish
    the missing bound for either kind of half check. We need the
    two registers and the object header to match the IR pointer,
    but we need no stack layout or promises from runtime helpers. *)

Definition guarded_site ge cfg l rest j p q side n rights al ac x need
    (rc : rctx) (lines : list line) :=
  let cx := rc_cx rc in
  let prefix := guard_lines cx side n rights al in
  let failure := failure_label_aligned cx n rights al in
  let fr := c_frame cfg in
  let m := c_mem cfg in
  exists setup i,
    let raw := rraw_access rc l (decimal i) ac in
    lines = setup ++ prefix ++ raw /\
    forall rt hs u a base c,
      lookup p (fr_env fr) = Some (WPtr (mkPtr a c)) ->
      get_reg S64 RAX u = a -> get_reg S64 RCX u = base ->
      guard_input u m base c ->
      guarded rt hs u prefix raw failure m a base c n rights al x need /\
      match access_res m a c n rights al with
      | Some (RVal _) => step ge cfg =
          Next (at_code cfg l rest j (put q (WPtr (mkPtr a c)) (fr_env fr)) m)
      | Some (RTrap why) => step ge cfg = Done (Trap why)
      | _ => False
      end.

(** For any reached full or half check paired with a heap operation
    at offset zero, the allocated function contains a guard for that
    operation. A failed check skips the access. Fallthrough gives
    permission for the operation in the current IR memory. *)
Theorem reached_guard md globals main args initial m fuel s0 cfg s l rest j
    p q earlier side n rights al raw x need sy pl code :
  let ge := mkGenv md globals InterpRuntime.free in
  let fr := c_frame cfg in
  let test := aligned_test p q earlier side n rights al in
  checked_module md -> In (IFunc main) md -> call_frame main args = Some initial ->
  InterpRuntime.ready s0 m -> mreachable ge (mkConfig initial [] m fuel,s0) (cfg,s) ->
  fr_doomed fr = None -> fr_at fr = Exec l (test :: raw :: rest) j ->
  Validate.raw_access raw = Some (q,x,0,need) ->
  lower_function sy (fr_fn fr) = Some pl -> function_code_allocated sy (fr_fn fr) pl = Some code ->
  exists ac, Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac /\
    at_reached_access sy cfg pl code l side n rights al ac
      (guarded_site ge cfg l (raw :: rest) j p q side n rights al ac x need).
Proof.
  intros ge fr test Md Main Call Ready Run Clear At Raw Lower Emit.
  destruct (reached_position md globals main args initial m fuel s0 cfg s l _ j
    Md Main Call Ready Run At) as [Fn [b [k [Block [Label [Here _]]]]]].
  destruct (lowered_access sy md (fr_fn fr) pl b k raw rest p q earlier side n rights al x need
    Md Fn Block Here Raw Lower) as [ac [Select [Zero Place]]].
  exists ac. split; [exact Select|]. exists b. split; [exact Block|]. split; [exact Label|].
  refine (proj2 (proj2 (checked_slice sy md (fr_fn fr) pl code b k raw rest p q earlier
    side n rights al ac x need
    (fun rc _ => guarded_site ge cfg l (raw :: rest) j p q side n rights al ac x need rc)
    Md Fn Block Here Raw Select Zero Lower Emit _))).
  intros rc body ei Context Layout Origin Span Cover Choice. rewrite Label.
  destruct (chosen_guard rc l _ _ _ _ _ _ _ _ _ Place Choice) as [setup [i Lines]].
  exists setup, i. split; [exact Lines|]. intros rt hs u a base c Ptr A B Input.
  assert (Known : test_inputs (fr_env fr) p earlier side a c /\
      prior_access side (c_mem cfg) a c n).
  { destruct side as [bd|]; [|exact (conj (conj Ptr I) I)].
    exact (reached_half_inputs md globals main args initial m fuel s0 cfg s
      l p q earlier bd n rights al (raw :: rest) j a c Md Main Call Ready Run Clear At Ptr). }
  destruct Known as [Inputs Prior].
  pose proof (guarded_registers rt hs (rc_cx rc) u _ (c_mem cfg) a base c side n rights al x need
    Span Cover Input A B Prior (skips_access rc l (decimal i) p ac n rights al Span Place)) as Guard.
  split; [exact Guard|].
  assert (Exact : raw_address a 0 = a).
  { rewrite <- A. unfold raw_address. rewrite Z.add_0_r. apply Z.mod_small. apply get_reg_range. }
  pose proof (test_step ge cfg l (raw :: rest) j (fr_env fr) (c_mem cfg) p q earlier side
    a c n rights al) as IR.
  fold test in IR. unfold fr in IR. rewrite (current_code cfg _ _ _ Clear At) in IR.
  destruct Guard as [t [_ [_ [_ [_ Decision]]]]].
  destruct (access_res (c_mem cfg) a c n rights al) as [[[]|why|why]|];
    try contradiction; exact (IR _ Inputs Exact (proj1 (proj1 Span)) Prior eq_refl).
Qed.

(** ## Permission or a jump

    These two consequences use the machine's control flow. They
    also apply when the raw instructions contain runtime calls.
    Changing the skipped instructions cannot change the result of
    a failed check provided they do not define its target label. *)

Theorem fallthrough_authorized rt hs u prefix raw failure m a base c n rights al x need t trace :
  guarded rt hs u prefix raw failure m a base c n rights al x need ->
  run_flow rt hs prefix u = Some (None,t,trace) ->
  trace = [] /\ get_reg S64 RAX t = a /\ get_reg S64 RCX t = base /\
  access_res m a c n rights al = Some ok /\ authorized m c x need t.
Proof.
  intros [v [_ [_ [A [B Guard]]]]] Run.
  destruct (access_res m a c n rights al) as [[[]|why|why]|]; try contradiction;
    rewrite (proj1 Guard) in Run; [|discriminate].
  injection Run as <- <-. exact (conj eq_refl (conj A (conj B (conj eq_refl (proj1 (proj2 Guard)))))).
Qed.

Theorem denied_skips_access rt hs u prefix raw failure m a base c n rights al x need :
  let sz := Validate.access_size_align x in
  guarded rt hs u prefix raw failure m a base c n rights al x need ->
  access_res m a c (fst sz) need (snd sz) <> Some ok ->
  exists t, bytes t = bytes u /\ scratch_only u t /\
    run_flow rt hs (prefix ++ raw) u = Some (Some failure,t,[]) /\
    forall other, avoids failure other = true ->
      run_flow rt hs (prefix ++ other) u = Some (Some failure,t,[]).
Proof.
  intros sz [t [Keep [Bytes [A [_ Guard]]]]] Denied.
  destruct (access_res m a c n rights al) as [[[]|why|why]|]; try contradiction.
  - exfalso. apply Denied. destruct Guard as [_ [Permission _]].
    unfold authorized in Permission. unfold sz.
    destruct (Validate.access_size_align x). now rewrite A in Permission.
  - destruct Guard as [Jump [_ Skipped]]. exists t.
    split; [exact Bytes|]. split; [exact Keep|]. split; [exact Skipped|].
    intros other Avoid. exact (flow_exit rt hs prefix other u t [] failure Jump Avoid).
Qed.

(** We can also ask whether the machine loads the right pointer
    before it checks the address. We start where the compiler saved
    the pointer and follow the reload. This covers every half check
    and every access that can call a helper. *)
Theorem reached_reload md globals main args initial m fuel s0 cfg s l rest j
    p q earlier side n rights al raw ac x need sy pl code :
  let ge := mkGenv md globals InterpRuntime.free in
  let fr := c_frame cfg in
  let test := aligned_test p q earlier side n rights al in
  checked_module md -> In (IFunc main) md -> call_frame main args = Some initial ->
  InterpRuntime.ready s0 m -> mreachable ge (mkConfig initial [] m fuel,s0) (cfg,s) ->
  fr_doomed fr = None -> fr_at fr = Exec l (test :: raw :: rest) j ->
  Validate.raw_access raw = Some (q,x,0,need) ->
  Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac ->
  requires_separate (plan_reads pl) p side ac ->
  lower_function sy (fr_fn fr) = Some pl -> function_code_allocated sy (fr_fn fr) pl = Some code ->
  at_reached_access sy cfg pl code l side n rights al ac (fun rc lines =>
    let cx := rc_cx rc in
    let prefix := allocated_prefix rc p side n rights al in
    exists i, let body := rraw_access rc l (decimal i) ac in
      lines = prefix ++ body /\
      forall rt hs u a base c,
        lookup p (fr_env fr) = Some (WPtr (mkPtr a c)) ->
        frame_encodable cx -> frame_placed cx u -> allocated_pointer rc u p a base ->
        heap_operand cx u (c_mem cfg) a n base c None ->
        guarded rt hs u prefix body (failure_label_aligned cx n rights al)
          (c_mem cfg) a base c n rights al x need).
Proof.
  intros ge fr test Md Main Call Ready Run Clear At Raw Select Separate Lower Emit.
  destruct (reached_position md globals main args initial m fuel s0 cfg s l _ j
    Md Main Call Ready Run At) as [Fn [b [k [Block [Label [Here _]]]]]].
  destruct (lowered_access sy md (fr_fn fr) pl b k raw rest p q earlier side n rights al x need
    Md Fn Block Here Raw Lower) as [ac' [Selected [Zero Place]]].
  rewrite Select in Selected. injection Selected as <-.
  apply (reached_separate md globals main args initial m fuel s0 cfg s l rest j
    p q earlier side n rights al raw ac x need sy pl code _
    Md Main Call Ready Run Clear At Raw Select Zero Place Separate Lower Emit).
  intros rc i Context Origin Layout Span Cover Evidence.
  exists i. split; [now apply allocated_access_lines|].
  intros rt hs u a base c Ptr E F Home Obj.
  exact (guarded_reload rt hs rc l i p ac u (c_mem cfg) a base c side n rights al x need
    Span Cover Place Layout E F Home (proj2 (Evidence u a base c Ptr Obj))).
Qed.
