(** A check on a named local refers to a particular object in
    the frame. We identify the object in the selected register
    layout and the guard at the computed line index. The same
    occurrence determines the operand instructions that follow
    the guard. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate.
From Backend Require Import Text Asm Plan Abi Layout EmitInst Emit Regs Amd64Lowering
  Amd64ReusedCheck Amd64ReusePosition Amd64SelectedAccess Amd64PairedLines
  Amd64Survives Amd64AllocatedChoice Amd64Flow Amd64LoopGuard Amd64NativeReuseSetup
  Amd64LocalAccess Amd64LocalAccessSource Amd64LocalAccessLayout Amd64LocalAccessGuard
  Amd64LocalAccessOperand Amd64LocalAccessKinds Amd64LocalAccessSite
  Amd64StaticUses Amd64StaticUsesIndex Amd64StaticUsesSelect Amd64StaticUsesLines
  Amd64StaticUsesMap.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The object in the selected frame

    The validator excludes named local objects from a
    function that uses the stack fallback for [setjmp].
    The register emitter keeps a local check separate from
    any preceding pointer calculation. *)

Lemma selected_local_layout sy f pl code pb j lines id off n r al ac extent :
  function_code_allocated sy f pl = Some code ->
  setjmp_func f = false -> local_planned pl id extent ->
  selected_lines sy f pl pb j (FFused (CheckLocal id off n r al) ac) lines ->
  exists rc,
    allocated_context sy f pl = Some rc /\ accepted_homes f pl rc /\
    local_layout (rc_cx rc) id extent /\
    lines = local_guard (rc_cx rc) (pb_label pb) (decimal (Z.of_nat j)) id off n r al ++
      local_body (ReuseAllocated rc) (pb_label pb) (Z.of_nat j) ac.
Proof.
  intros Emit Stack Planned Selection. unfold selected_lines in Selection.
  rewrite Stack in Selection.
  destruct Selection as (rc & ei & Context & Homes & Id & Pick & ->).
  destruct (allocated_body_at _ _ _ _ Emit) as (rc' & post & Built & Choice & _).
  rewrite Context in Built. injection Built as <-.
  exists rc. split; [exact Context|]. split; [exact Homes|].
  split; [exact (local_selected_layout _ _ _ _ _ _ Choice Planned)|].
  cbn [chosen_access] in Pick.
  destruct Pick as [i|i d o args lower size rights align before after Pair Full Ptr Call Once];
    [|discriminate].
  cbn [last_index] in Id. now subst i.
Qed.

(** ## The guard at this occurrence

    When the constant offset fails the comparison, execution
    from the beginning of the sequence cannot reach its
    payload. The entry test also covers visits that originate
    elsewhere in the procedure. *)

Definition mapped_local sy f pl code ordinal b k raw q id off n r al x need :=
  let j := plan_index (b_insts b) k in
  let i := Z.of_nat j in
  setjmp_func f = false /\
  exists pb rc obj ac pc,
    let cx := rc_cx rc in
    let em := ReuseAllocated rc in
    let guard := local_guard cx (b_label b) (decimal i) id off n r al in
    let first := pc + List.length guard in
    let body := local_body em (b_label b) i ac in
    nth_error (pl_blocks pl) ordinal = Some pb /\ pb_label pb = b_label b /\
    nth_error (pb_insts pb) j = Some (PInst (FFused (CheckLocal id off n r al) ac)) /\
    allocated_context sy f pl = Some rc /\ accepted_homes f pl rc /\
    In (id,ls_size obj) (local_objects f) /\ (0 <= ls_size obj < 2 ^ 31)%Z /\
    nm_find id (cx_locals cx) = Some obj /\ local_bounds obj (cx_size cx) /\
    Fuse.proven_access Fuse.Local raw q (AtLocal id off) = Some ac /\
    located_lines sy f pl ordinal k = Some (pc,guard ++ body) /\
    placed_at code pc guard /\ placed_at code first body /\
    (local_pass off (ls_size obj) n al = false ->
      forall rt hs s rest, run_flow rt hs (guard ++ body ++ rest) s = None) /\
    (forall rt hs entry s, local_entry code entry pc obj off n al = true ->
      local_entries rt hs entry code s first obj off n al) /\
    local_operands code pc first em ac obj off n al x need.

Theorem local_position sy md f pl code ordinal b k raw rest q id off n r al x delta need :
  Validate.valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) ->
  skipn k (b_insts b) = raw :: rest ->
  Validate.raw_access raw = Some (q,x,delta,need) ->
  pending_check (b_insts b) k = Some (Let q A (CheckLocal id off n r al) []) ->
  lower_function sy f = Some pl ->
  (if setjmp_func f then Some (Emit.function_code false pl) else function_code_allocated sy f pl)
    = Some code ->
  positioned_use sy md f pl code ordinal b k raw q ->
  delta = 0%Z /\ local_parameters off n al /\ covers_operand x need n r al /\
  mapped_local sy f pl code ordinal b k raw q id off n r al x need.
Proof.
  intros Valid Fn Block Here Raw Pending Lower Emit
    (pb & fi & pc & lines & Plan & Label & At & Use & Position & Selection & Lines).
  unfold fused_use in Use. rewrite Pending in Use. destruct Use as (c & ac & -> & Pair).
  destruct (Amd64LocalAccessSite.paired_local _ _ _ _ _ _ _ _ _ Pair) as (-> & Selected).
  destruct (pending_before _ _ _ _ _ Here Pending) as (j & _ & Before).
  destruct (validated_local_plan _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Valid Fn Block Before Raw Lower) as
    (-> & Params & Covers & Well & Stack & extent & _ & _ & Declared & Size & Planned & _).
  rewrite Stack in Emit.
  destruct (selected_local_layout _ _ _ _ _ _ _ _ _ _ _ _ _ _ Emit Stack Planned Selection)
    as (rc & Context & Homes & (obj & Found & <- & Bounds) & Eq).
  rewrite Label in Eq. subst lines.
  destruct (placed_split _ _ _ _ Lines) as [Guard Body].
  split; [reflexivity|]. split; [exact Params|]. split; [exact Covers|].
  split; [exact Stack|]. exists pb,rc,obj,ac,pc. intros cx em guard first body.
  split; [exact Plan|]. split; [exact Label|]. split; [exact At|].
  split; [exact Context|]. split; [exact Homes|]. split; [exact Declared|].
  split; [exact Size|]. split; [exact Found|]. split; [exact Bounds|].
  split; [exact Selected|]. split; [exact Position|]. split; [exact Guard|]. split; [exact Body|].
  split.
  { intros Rejected rt hs s suffix.
    exact (local_rejects _ _ _ _ _ _ _ _ _ _ _ _ _ Found Params Size Rejected). }
  assert (Entry : forall rt hs entry s, local_entry code entry pc obj off n al = true ->
    local_entries rt hs entry code s first obj off n al).
  { intros rt hs entry s Single tick w Seen.
    exact (arrival_local_guard _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Found Params Size Guard Single Seen). }
  split; [exact Entry|].
  eapply emitted_local_operands; [exact Bounds|exact Params|exact Covers|exact Selected|
    exact Raw|exact Well|exact Body|exact Entry].
Qed.
