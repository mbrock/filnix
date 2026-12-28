(** The allocated compiler can supply a certificate
    for a counted loop. The producer reads the width
    from the emitted check. It uses the register map
    to explain the moves between that check and the
    final subtraction. The checker receives the full
    listing, including both paths through the poll. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain Amd64EmitPair Amd64EmitLinks Amd64EmitGraph Amd64EmitJump
  Amd64Checks Amd64Guarded Amd64LoopGuard Amd64AuditGuard Amd64AuditFindGuard
  Amd64AuditOperand Amd64EmitSpan Amd64EmitBounds
  Amd64EmitEnd Amd64Patch Amd64PatchBody Amd64PatchCode Amd64ByteFamily Amd64PatchEntry
  Amd64EmitLiteral Amd64PatchStore Amd64EmitWords Amd64EmitWordStep Amd64EmitWordRun
  Amd64WordMoves Amd64MovesFuse Amd64MovesPlan Amd64MovesBlocks Amd64MovesCode
  Amd64CopyLoop Amd64CopyEvidence Amd64CopyBody Amd64CopyCode Amd64CopyEntry
  Amd64EmitBranch Amd64CopyBackedge Amd64MovesSupport Amd64CopyGuard Amd64CopyGraph
  Fuse Abi Emit EmitModule Amd64Compiled Amd64AuditInterface Amd64AuditSafety
  Amd64Survives Amd64StaticUsesLines Amd64PatchFuse Amd64EmitSafety Amd64EmitValidate
  Amd64CopyPlan Amd64CopyBlocks Amd64BufferModule.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


(** Only the rows and the gaps enter the table.
    The code proof locates these rows in the actual
    body that the emitter selected. *)
Definition copy_table n rows :=
  graph_table frag_rows copy_prefix (copy_fragments n [] rows) (copy_info n).

Definition explain_copy_block rc blocks :=
  match blocks with
  | [_;mkEBlock _ _ (EPlain _ (PInst (FFused (Check 0 n Write 1)
      (ATouch (AtValue (Tmp _))))) :: rest) (EJumpCmp Ne L _ _ _ _);_] =>
    option_map (copy_table n) (explain_steps rc copy_nonzero (copy_authorized n) (removelast rest))
  | _ => None
  end.

Definition certify_copy_loop (_ : Syntax.module) (_ : func) pl rc (_ : list line) (_ : interface) :=
  explain_copy_block rc (allocated_blocks pl).

Lemma explain_copy_plan md f sy code it n ms :
  certify_copy_loop md f (copy_plan n ms) (copy_rc sy) code it =
    Some (copy_table n (copy_cells n ms)).
Proof.
  unfold certify_copy_loop. rewrite copy_selected.
  cbn [copy_eblocks copy_instructions move_instructions move_check patch_pointer app
       copy_jump explain_copy_block].
  now rewrite removelast_last, explain_copies.
Qed.

Lemma copy_table_graph n ms :
  copy_table n (copy_cells n ms) =
    graph_table frag_rows copy_prefix (copy_graph n ms) (copy_info n).
Proof. reflexivity. Qed.


(** ## The compiler theorem

    Validation gives the interval facts for every
    move. The input family bounds the encoding of the
    check size. We derive the plan, the allocation,
    the listing and the accepted table from those
    two hypotheses. *)

Theorem copy_loops_certified : certifies copy_loops certify_copy_loop.
Proof.
  intros md Valid (n & s & d & ms & Size & ->) f [Member|[]] sy.
  injection Member as <-.
  exists (copy_plan n (moves s d ms)), (copy_rc sy),
    (copy_listing n (moves s d ms)), copy_interface, (copy_table n (copy_cells n (moves s d ms))).
  split; [now apply copy_lower|].
  split; [apply copy_context|].
  split; [apply copy_emitted|].
  split; [now apply copy_compiled|].
  split; [now apply copy_contract|].
  split; [apply explain_copy_plan|].
  rewrite copy_table_graph. exact (loop_table_checked _ _ _ _ Valid Size).
Qed.

Theorem copy_loops_safe md :
  valid md = Some true -> copy_loops md ->
  forall f, In (IFunc f) md ->
  let sy := module_symbols md in
  exists code it, item_code_allocated sy (IFunc f) = Some code /\
    function_interface sy f = Some it /\ safe_entry sy f it code.
Proof. exact (certified_safe _ _ copy_loops_certified md). Qed.

Lemma no_thunks_copy sy n s d ms :
  module_thunk_calls sy (loop_module n s d ms) = [].
Proof.
  unfold module_thunk_calls, loop_module, copy_loop, copy_trip, move_insts, moves.
  cbn [flat_map fn_blocks b_insts map app word_move direction].
  induction ms as [|[[] off] ms IH]; [reflexivity|exact IH|exact IH].
Qed.

Theorem copy_output n s d ms :
  valid (loop_module n s d ms) = Some true -> n <= 2147483647 ->
  certified_output certify_copy_loop (loop_module n s d ms) (copy_loop n s d ms)
    copy_interface (copy_listing n (moves s d ms)).
Proof.
  intros Valid Size.
  eapply certified_single; [exact copy_loops_certified|exact Valid| | | |].
  - exists n,s,d,ms. now split.
  - exact (copy_compiled _ _ _ _ _ Valid Size).
  - exact (copy_contract _ _ _ _ _ Valid Size).
  - apply no_thunks_copy.
Qed.
