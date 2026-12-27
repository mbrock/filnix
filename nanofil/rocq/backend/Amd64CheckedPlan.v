(** A check and its access occupy two positions in a validated
    block. The [[fusion]] pass consumes both at once. We follow
    them from their positions in the source to the instruction
    in the lowering plan. In particular, we can locate an ordinary
    or atomic pointer store without assuming that instruction
    already occurs in the plan. *)

From Stdlib Require Import List ZArith Bool.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Validate
  Evidence Walk Sites Single Invariant.
From Backend Require Import Plan Abi Layout Regs Amd64Layout Amd64Checks Amd64Access Amd64Pair
  Amd64Covering Amd64ReusedCheck Amd64ProofSources Amd64ProofMaps Amd64ProofPrefix
  Amd64Lowering Amd64ReusedPlan Amd64ReusePosition Amd64FunctionStore Amd64Labels Amd64AllocatedFailure.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The start of the pair

    At the second position, the [[validator]] still sees the check
    immediately before it. This gives us the prefix leading up to
    both instructions, even if an earlier check consumed two
    positions of its own. *)

Lemma paired_prefix md f b k test raw rest :
  checked_module md -> In (IFunc f) md -> In b (fn_blocks f) ->
  skipn k (b_insts b) = test :: raw :: rest ->
  pass_special test = true ->
  exists entry live out, sourced f entry /\
    validation_prefix (fn_src md f) (b_insts b) entry (test :: raw :: rest) live /\
    checked_inst_rest (fn_src md f) test (raw :: rest) live = Some out.
Proof.
  intros Md Fn Block Here Special.
  destruct (skipn_cons _ _ _ _ _ Here) as [At [Next _]].
  destruct (validated_position md f b (S k) raw rest Md Fn Block Next)
    as [entry [live [out [_ [_ [Src [Prefix [_ Walk]]]]]]]].
  cbn [pending_check] in Prefix, Walk. rewrite At, Special in Prefix, Walk.
  destruct (walks_cons _ _ _ _ _ Walk) as [tail [after [Valid _]]].
  exists entry, live, (tail,after). auto.
Qed.

Local Lemma prepared_access raw q p ac rest :
  Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac ->
  Fuse.prepared_insts (raw :: rest) = raw :: Fuse.prepared_insts rest.
Proof.
  rewrite prepared_cons.
  destruct raw as [d t o args| | | | | | | | | | ]; try reflexivity; try discriminate.
  destruct t; try reflexivity. destruct o; try reflexivity; discriminate.
Qed.

(** Preparation removes source locations and treats a scheduled
    check as a check of the entire span. A raw access survives
    preparation and still follows its check. *)
Theorem checked_plan sy md f pl b k test raw rest p q earlier side n rights al ac :
  checked_module md -> In (IFunc f) md -> In b (fn_blocks f) ->
  skipn k (b_insts b) = test :: raw :: rest ->
  pass_special test = true ->
  prepare_check test = aligned_test p q earlier side n rights al ->
  Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac ->
  Fuse.access_offset ac = 0 ->
  lower_function sy f = Some pl ->
  Fuse.emitted_check (aligned_check side n rights al) = true /\
  (exists live out, checked_inst_rest (fn_src md f) test (raw :: rest) live = Some out) /\
  exists pb, In pb (pl_blocks pl) /\ pb_label pb = b_label b /\
    In (PInst (FFused (aligned_check side n rights al) ac)) (pb_insts pb).
Proof.
  intros Md Fn Block Here Special Normal Select Zero Lower.
  destruct (paired_prefix _ _ _ _ _ _ _ Md Fn Block Here Special)
    as [entry [live [out [Sources [Prefix Valid]]]]].
  destruct (lowered_block _ _ _ _ Lower Block) as [code [pb [Run [InPlan [Label Keep]]]]].
  destruct (matching_prefix _ _ _ _ _ _ _ Block Sources Run Prefix)
    as [_ [_ [pr [acc [_ [Emit _]]]]]].
  assert (Loc : location test = false) by (destruct test; try reflexivity; discriminate).
  rewrite prepared_cons, Loc, Normal, (prepared_access _ _ _ _ _ Select) in Emit.
  rewrite fused_cons, select_check in Emit.
  assert (Test : Fuse.emitted_check (aligned_check side n rights al) = true).
  { destruct (Fuse.emitted_check _) eqn:E; [reflexivity|].
    destruct side; cbn [Fuse.fused_inst aligned_test] in Emit;
      rewrite Select, E in Emit; discriminate. }
  split; [exact Test|]. split; [eauto|].
  pose proof (proj1 (emitted_span _ _ _ _) Test) as Span.
  rewrite (fuse_check_access _ _ _ _ _ _ _ _ _ _ Span Select Zero) in Emit.
  exists pb. split; [exact InPlan|]. split; [exact Label|].
  apply Keep; [|reflexivity]. exact (fused_member _ _ _ _ _ _ Emit (or_introl eq_refl)).
Qed.

(** ## Ordinary and atomic pointer stores

    The validation rule supplies the size, alignment and write
    permission of the access. The allocator keeps the store in a
    separate instruction since it may call the runtime. These facts
    let us use the proof about the frame link and the store lines. *)

Definition store_reports code b atomic p side n rights al v :=
  let pi := store_instruction atomic p side n rights al v in
  exists rc i pre suffix,
    let lines := reinst_lines rc b (EPlain i pi) ++ suffix in
    code = pre ++ lines /\
    forall rt hs s thread origin descriptor m a base c why,
      reports_check rt hs rc lines s thread origin descriptor m p a base c
        side n rights al why.

(** The store proof locates both the frame link and the access.
    When labels are unique, a failed check also reaches the
    reporter. Successful encoding establishes that condition. *)
Theorem compiled_pointer_store sy md f pl code b k atomic p q earlier side n rights al v rest :
  let test := aligned_test p q earlier side n rights al in
  let raw := RawStorePointer 0 v (Tmp q) (store_protocol atomic) in
  checked_module md -> In (IFunc f) md -> In b (fn_blocks f) ->
  skipn k (b_insts b) = test :: raw :: rest ->
  lower_function sy f = Some pl -> function_code_allocated sy f pl = Some code ->
  supported_check n al /\ covers_operand XPtr Write n rights al /\
  function_store_agrees code (b_label b) atomic p side n rights al v /\
  (unique_labels code = true -> store_reports code (b_label b) atomic p side n rights al v).
Proof.
  intros test raw Md Fn Block Here Lower Emit.
  pose proof (validated_locals _ _ _ _ (proj1 Md) Fn Lower) as Sized.
  set (ac := AStorePointer 0 v (AtValue (Tmp p)) (store_protocol atomic)).
  assert (Select : Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac).
  { unfold raw. cbn [Fuse.proven_access]. unfold name_eqb. rewrite term_eqb_refl.
    destruct atomic; reflexivity. }
  destruct (checked_plan sy md f pl b k test raw rest p q earlier side n rights al ac
    Md Fn Block Here ltac:(destruct side; reflexivity) ltac:(destruct side; reflexivity)
    Select eq_refl Lower)
    as [Size [[live [out Valid]] [pb [InPlan [Label Inst]]]]].
  destruct (accepted_span _ p q earlier side n rights al raw rest live out XPtr Write
    Valid eq_refl Size) as [Span Cover].
  split; [exact Span|]. split; [exact Cover|]. rewrite <- Label.
  split.
  - exact (allocated_function_store sy f pl code pb atomic p side n rights al v
             Emit Sized InPlan Inst).
  - intro Unique. exact (allocated_rejected_store sy f pl code pb side n rights al p v
      (store_protocol atomic) Emit Unique Sized InPlan Inst Span).
Qed.
