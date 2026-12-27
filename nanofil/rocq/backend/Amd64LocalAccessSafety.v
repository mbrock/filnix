(** We start from a validated function and the machine code
    chosen for it. A single check of the procedure's branch
    targets covers every access to a named stack object.
    We locate the actual memory instructions and recover the
    [[check]] that ran on each visit.

    A placed and aligned frame keeps those operands within
    the declared local. Other objects, saved registers and
    the return address keep their bytes. For an extended
    constant the setup also needs scratch space below the
    stack pointer. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate.
From Backend Require Import Text Asm Plan Abi Layout EmitInst Emit Regs Amd64Lowering
  Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64ReusedCheck Amd64Survives Amd64AllocatedChoice Amd64LoopGuard Amd64LoopOperand
  Amd64LoopAccess Amd64NativeReuseSetup Amd64NativeReuse Amd64NativeReuseSites
  Amd64ScalarMove Amd64LocalAccess Amd64LocalAccessSource Amd64LocalAccessLayout
  Amd64LocalAccessGuard Amd64LocalAccessOperand Amd64LocalAccessPointer
  Amd64LocalAccessKinds Amd64LocalAccessSite Amd64LocalAccessPreserve
  Amd64LocalAccessAttempts Amd64LocalAccessX87 Amd64StaticUsesMappedX87
  Amd64ControlTargets Amd64ControlEntry.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The dynamic guarantee

    A scalar has one memory operand. A pointer has two, and
    we include the first word's effects in the second attempt.
    An extended transfer uses the x87 stack and ten bytes. *)

Inductive protected_operands code entry first em id ac obj off n al x need : Prop :=
| ProtectedScalar z l :
    scalar_payload ac = Some z ->
    integer_kind ac = Some (x,need) ->
    (forall rt hs s,
      protected_line rt hs entry code s first em id obj LocalPayload off n al x need
        (reuse_moves em ac) l z (mkAddress (payload_register ac) 0)) ->
    protected_operands code entry first em id ac obj off n al x need
| ProtectedPointer src :
    local_pointer_source ac src -> x = XPtr -> need = local_mode src ->
    placed_at code first (local_pointer_code em src) ->
    (forall rt hs s,
      local_pointer_attempts rt hs entry code s first em src obj off n al) ->
    (forall rt hs s area,
      protected_line rt hs entry code s first em id obj area off n al XPtr (local_mode src)
        (local_word_offset em src area) (local_word_line src area) S64 (local_word_address area)) ->
    protected_operands code entry first em id ac obj off n al x need
| ProtectedExtended :
    extended_payload ac x need -> extended_at code first em ac x need ->
    (forall rt hs s, local_extended_attempts rt hs entry code s first em id ac obj off n al need) ->
    protected_operands code entry first em id ac obj off n al x need.

Local Lemma ten_bytes ac x need :
  local_kind ac x need -> access_size_align x = (10,8)%Z ->
  extended_payload ac x need.
Proof.
  intros Kind Size. destruct Kind as [ac x need z Width Typed| | | |];
    try discriminate Size; try constructor.
  pose proof (scalar_width _ _ _ _ Typed Width) as Bytes. rewrite Size in Bytes.
  destruct z; discriminate.
Qed.

Lemma protect_operands code entry pc first em id ac obj off n r al x need :
  isolated_layout em ->
  nm_find id (cx_locals (reuse_context em)) = Some obj ->
  local_parameters off n al -> covers_operand x need n r al ->
  local_kind ac x need ->
  local_entry code entry pc obj off n al = true ->
  (forall rt hs s, local_entries rt hs entry code s first obj off n al) ->
  local_operands code pc first em ac obj off n al x need ->
  protected_operands code entry first em id ac obj off n al x need.
Proof.
  intros Layout Found Params Covers Kind Single Entries Operands.
  destruct Operands as
    [z l Width Typed At _ Attempts|src Source -> -> Here Attempts|_ Size Here].
  - eapply ProtectedScalar; [exact Width|exact Typed|].
    intros rt hs s. eapply protected_scalar;
      [exact Layout|exact Found|exact Width|exact At|now apply Attempts].
  - eapply ProtectedPointer;
      [exact Source|reflexivity|reflexivity|exact Here| |].
    + intros rt hs s. now apply Attempts.
    + intros rt hs s. apply protected_pointer;
        [exact Layout|exact Found|exact Params|exact (proj1 Covers)|now apply Attempts].
  - pose proof (ten_bytes _ _ _ Kind Size) as Extended.
    assert (At : extended_at code first em ac x need).
    { split; [exact Size|]. split; [exact Here|].
      apply Here. rewrite nth_error_app2 by lia. now rewrite Nat.sub_diag. }
    assert (Width : (10 <= n)%Z).
    { unfold covers_operand in Covers. rewrite Size in Covers. exact (proj1 Covers). }
    apply ProtectedExtended; [exact Extended|exact At|].
    intros rt hs s. eapply protected_extended;
      [exact Layout|exact Found|exact Params|exact Width|exact Extended|exact At|apply Entries].
Qed.

(** ## The instructions in the procedure

    The site records the actual frame and the extent declared
    in the IR. The branch count rules out a jump around the
    guard. We can then use the same local proof on every visit
    without checking the incoming edges again. *)

Definition protected_site f code entry b raw q id off n r al x need em :=
  exists obj pre i ac post,
    let cx := reuse_context em in
    let guard := local_guard cx (b_label b) (decimal i) id off n r al in
    let first := List.length pre + List.length guard in
    let body := local_body em (b_label b) i ac in
    In (id,ls_size obj) (local_objects f) /\ (0 <= ls_size obj < 2 ^ 31)%Z /\
    nm_find id (cx_locals cx) = Some obj /\ local_bounds obj (cx_size cx) /\
    Fuse.proven_access Fuse.Local raw q (AtLocal id off) = Some ac /\
    code = pre ++ guard ++ body ++ post /\
    (local_pass off (ls_size obj) n al = false ->
      forall rt hs s, run_flow rt hs (guard ++ body ++ post) s = None) /\
    (forall rt hs s, local_entries rt hs entry code s first obj off n al) /\
    protected_operands code entry first em id ac obj off n al x need.

Lemma protect_site md f code entry b raw q id off n r al x need em :
  local_parameters off n al -> covers_operand x need n r al ->
  valid_inst md (temp_defs f) raw = true ->
  Validate.raw_access raw = Some (q,x,0%Z,need) ->
  isolated_layout em -> checked_targets code entry = true ->
  local_site f code b raw q id off n r al x need em ->
  protected_site f code entry b raw q id off n r al x need em.
Proof.
  intros Params Covers Valid Raw Layout Checked
    (obj & pre & i & ac & post & Declared & Size & Found & Bounds &
     Selected & Code & Reject & Entries & Operands).
  exists obj,pre,i,ac,post. intros cx guard first body.
  split; [exact Declared|]. split; [exact Size|]. split; [exact Found|].
  split; [exact Bounds|]. split; [exact Selected|]. split; [exact Code|].
  split; [exact Reject|].
  assert (Placed : placed_at code (List.length pre) guard)
    by (rewrite Code; apply placed_in_piece).
  pose proof (checked_local_entry _ _ _ _ _ _ _ _ _ _ _ _ Checked Found Placed) as Single.
  assert (Visit : forall rt hs s, local_entries rt hs entry code s first obj off n al)
    by (intros rt hs s; exact (Entries rt hs entry s Single)).
  split; [exact Visit|].
  eapply protect_operands;
    [exact Layout|exact Found|exact Params|exact Covers| |exact Single|exact Visit|exact Operands].
  exact (selected_local_kind _ _ _ _ _ _ _ _ _ Selected Raw Valid).
Qed.

(** ## The compiler's choice

    The ordinary compiler uses the allocated code for every
    validated function containing a named local. We also give
    the corresponding theorem for a direct invocation of the
    stack emitter. *)

Definition local_safety f pl code entry :=
  forall b k raw rest q id off n r al x delta need,
    In b (fn_blocks f) ->
    skipn k (b_insts b) = Let q A (CheckLocal id off n r al) [] :: raw :: rest ->
    Validate.raw_access raw = Some (q,x,delta,need) ->
    delta = 0%Z /\ local_parameters off n al /\ covers_operand x need n r al /\
    exists em, reuse_emission f pl em /\ isolated_layout em /\
      protected_site f code entry b raw q id off n r al x need em.

Theorem validated_local_safety sy md f pl code entry :
  valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl ->
  (if setjmp_func f then Some (Emit.function_code false pl)
   else function_code_allocated sy f pl) = Some code ->
  checked_targets code entry = true ->
  local_safety f pl code entry.
Proof.
  intros Valid Fn Lower Emit Checked b k raw rest q id off n r al x delta need Block Position Raw.
  destruct (validated_local_plan _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Valid Fn Block Position Raw Lower)
    as (-> & Params & Covers & Well & Stack & extent & pb & ac & Declared & Size &
        Planned & InPlan & Label & Pair & Selected).
  rewrite Stack in Emit.
  destruct (local_register_lines _ _ _ _ _ _ _ _ _ _ _ Lower Emit InPlan Pair)
    as (rc & pre & i & post & Chosen & Homes & Code).
  rewrite Label in Code. split; [reflexivity|]. split; [exact Params|]. split; [exact Covers|].
  pose proof (selected_isolated_layout _ _ _ _ Chosen (proj1 Planned)) as Layout.
  exists (ReuseAllocated rc). split; [exact (conj Stack Homes)|]. split; [exact Layout|].
  eapply protect_site;
    [exact Params|exact Covers|exact Well|exact Raw|exact Layout|exact Checked|].
  eapply local_site_at; [exact Params|exact Covers|exact Well|exact Raw|exact Declared|
    exact Size|exact (local_selected_layout _ _ _ _ _ _ Chosen Planned)|exact Selected|exact Code].
Qed.

Theorem validated_local_stack_safety sy md f pl entry b k raw rest q id off n r al x delta need :
  let em := ReuseStack (plan_ctx pl) in
  let code := Emit.function_code false pl in
  valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl -> checked_targets code entry = true ->
  In b (fn_blocks f) ->
  skipn k (b_insts b) = Let q A (CheckLocal id off n r al) [] :: raw :: rest ->
  Validate.raw_access raw = Some (q,x,delta,need) ->
  delta = 0%Z /\ local_parameters off n al /\ covers_operand x need n r al /\
  isolated_layout em /\ protected_site f code entry b raw q id off n r al x need em.
Proof.
  intros em code Valid Fn Lower Checked Block Position Raw.
  destruct (validated_local_plan _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Valid Fn Block Position Raw Lower) as (-> & Params & Covers & Well & _).
  split; [reflexivity|]. split; [exact Params|]. split; [exact Covers|].
  pose proof (stack_isolated_layout _ (validated_locals _ _ _ _ Valid Fn Lower)) as Layout.
  split; [exact Layout|]. eapply protect_site;
    [exact Params|exact Covers|exact Well|exact Raw|exact Layout|exact Checked|].
  exact (proj2 (proj2 (proj2 (validated_local_stack _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Valid Fn Block Position Raw Lower)))).
Qed.
