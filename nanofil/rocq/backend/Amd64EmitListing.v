(** The allocated context records the compiler's choice
    of registers, slots and frame linkage. Once we know
    that choice, we can prove the exact listing without
    running the allocator again in the proof. The result
    includes all the failure handlers, object information
    and messages after the body. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse FrameSlots Abi Layout EmitInst Emit Regs
  Amd64Survives Amd64StaticUsesLines EmitObject.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition allocated_tail f pl rc :=
  let p := entry_plan f pl in
  let cx := rc_cx rc in
  let bs := pl_blocks pl in
  let kinds := access_check_kinds bs in
  let impl := impl_symbol (pl_sig p) (cx_name cx) in
  [label (special_label cx "exc")] ++
  rexc_exit_lines rc (pl_return p) ++
  flat_map (rcheck_fail_block rc) kinds ++
  not_function_block cx bs ++
  runreachable_block rc bs ++
  [Dir (DSize (LSym impl))] ++
  function_object_lines cx p impl ++
  origins cx p kinds ++
  unreachable_message cx bs.

Definition allocated_listing f pl rc :=
  allocated_head f pl rc ++ reblocks_lines_acc rc (allocated_blocks pl) [] ++
    allocated_tail f pl rc.

Theorem allocation_listing sy f pl :
  function_code_allocated sy f pl =
  option_map (allocated_listing f pl) (allocated_context sy f pl).
Proof.
  unfold function_code_allocated, allocated_context. cbn zeta.
  destruct (number_func_blocks _ _) as [[[tm cm] names] count].
  rewrite Amd64Survives.blocks_shared. fold (allocated_blocks pl).
  destruct (function_registers _ _ _ _ _); [|reflexivity].
  unfold entry_plan. cbn zeta. destruct (lines_reach_safepoint _).
  all: unfold allocated_listing, allocated_head, allocated_tail, symbol_lines, entry_plan;
    cbv beta iota zeta delta [option_map]; rewrite <- !app_assoc; reflexivity.
Qed.

Lemma listing_from_context sy f pl rc :
  allocated_context sy f pl = Some rc ->
  function_code_allocated sy f pl = Some (allocated_listing f pl rc).
Proof. intro Built. now rewrite allocation_listing, Built. Qed.

(** ## The body and handlers

    The emitter accumulates lines in reverse order.
    We expose the ordinary sequence of instructions,
    followed by the jump that can depend on the next
    block. The handler for a failed check depends only
    on the current frame and the kind of check. *)

Lemma block_contents rc b bs :
  emitted_block rc b bs =
    label (block_label (rc_cx rc) (eb_label b)) ::
    flat_map (reinst_lines rc (eb_label b)) (eb_insts b) ++
    rejump_lines rc (eb_label b) (option_map eb_label (hd_error bs)) (eb_jump b).
Proof.
  unfold emitted_block. rewrite Amd64Survives.instruction_lines.
  destruct bs; reflexivity.
Qed.

Lemma failure_symbols cx regs classes saves framed sy other k :
  rcheck_fail_block (mkRCtx cx regs classes saves framed sy) k =
  rcheck_fail_block (mkRCtx cx regs classes saves framed other) k.
Proof. reflexivity. Qed.

(** The emitted metadata can depend on the plan through
    the signature, object, frame and check kinds. The
    following equality separates the call and trap
    cases from functions with just check failures. *)
Lemma checked_tail f pl rc kinds impl :
  entry_plan f pl = pl ->
  pl_return pl = Registers ->
  access_check_kinds (pl_blocks pl) = kinds ->
  has_dispatch (pl_blocks pl) = false ->
  has_unreachable (pl_blocks pl) = false ->
  impl_symbol (pl_sig pl) (cx_name (rc_cx rc)) = impl ->
  let cx := rc_cx rc in
  allocated_tail f pl rc =
  (label (special_label cx "exc") :: rexc_exit_lines rc Registers) ++
  flat_map (rcheck_fail_block rc) kinds ++
  [Dir (DSize (LSym impl))] ++ function_object_lines cx pl impl ++ origins cx pl kinds.
Proof.
  intros Plan Return Kinds Dispatch Ends Symbol cx.
  unfold allocated_tail, not_function_block, runreachable_block, unreachable_message.
  now rewrite Plan, Return, Kinds, Dispatch, Ends, Symbol, app_nil_r.
Qed.
