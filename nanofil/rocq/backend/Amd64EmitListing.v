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
  destruct (allocate_regs _ _ _ _); [|reflexivity].
  unfold entry_plan. cbn zeta. destruct (lines_reach_safepoint _).
  all: unfold allocated_listing, allocated_head, allocated_tail, symbol_lines, entry_plan;
    cbv beta iota zeta delta [option_map]; rewrite <- !app_assoc; reflexivity.
Qed.

Lemma listing_from_context sy f pl rc :
  allocated_context sy f pl = Some rc ->
  function_code_allocated sy f pl = Some (allocated_listing f pl rc).
Proof. intro Built. now rewrite allocation_listing, Built. Qed.
