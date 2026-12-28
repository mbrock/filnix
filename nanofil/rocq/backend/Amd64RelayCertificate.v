(** We generate a certificate from the selected
    instructions and the register map. The shape
    of the second check determines the rows for
    the guard. We read the addresses for the
    remaining stores from their allocated homes. *)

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
  Amd64CopyPlan Amd64CopyBlocks Amd64BufferModule Amd64Access Amd64Overlay Amd64TwinWords
  Amd64Relay Amd64RelayFinal Amd64RelayFuse Amd64RelayPlan Amd64RelayBlocks Amd64RelayLayout
  Amd64RelayBody Amd64RelayCode Amd64RelayEntry Amd64RelayGuard Amd64RelayStores Amd64RelayGraph.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition relay_table inline d side cells :=
  graph_table frag_rows (relay_prefix_lines inline)
    (relay_fragments inline d side [] cells) (relay_info inline).

Definition explain_relay_tail rc d side rest :=
  let k := relay_authorized false d in
  option_map (relay_table false d side) (explain_steps rc k k (removelast rest)).

Definition explain_relay_body rc sites :=
  match sites with
  | EFlightFused _ _ _ Add [_;FValue (Const 0)] _ _ _ :: [_] =>
      Some (relay_table true 0 None [])
  | EPlain _ (PInst (FPlain (Flight _ Add [_;FValue (Const d)] _))) ::
    EPlain _ (PInst (FFused test _)) :: rest =>
      match test with
      | Check 0 8 Write 1 => explain_relay_tail rc d None rest
      | HalfCheck b 0 8 Write 1 => explain_relay_tail rc d (Some b) rest
      | _ => None
      end
  | _ => None
  end.

Definition certify_relay (_ : Syntax.module) (_ : func) pl rc (_ : list line) (_ : interface) :=
  match allocated_blocks pl with
  | [_;mkEBlock _ _ (EPlain _ (PInst (FFused (Check 0 8 Read 1) _)) :: rest)
      (EJumpCmp Ne L _ _ _ _);_] => explain_relay_body rc rest
  | _ => None
  end.

Lemma explain_relay_plan md f sy code it d ws :
  relay_shape d ws ->
  let inline := relay_inline d ws in
  let side := relay_side d in
  certify_relay md f (relay_plan d side ws) (relay_rc sy inline) code it =
    Some (relay_table inline d side (extra_rows d ws)).
Proof.
  intros [_ Shape]. unfold certify_relay. rewrite relay_selected.
  cbn [relay_eblocks relay_instructions load_word copy_jump]. unfold relay_middle.
  fold (relay_inline d ws). destruct (relay_inline d ws).
  - destruct (Shape eq_refl) as [-> ->]. reflexivity.
  - destruct (relay_side d).
    all: cbn [app flight guarded_word aligned_check explain_relay_body]; unfold explain_relay_tail;
      rewrite removelast_last, explain_extras; reflexivity.
Qed.


Lemma relay_table_graph inline d side ws :
  relay_table inline d side (extra_rows d ws) =
    graph_table frag_rows (relay_prefix_lines inline) (relay_graph inline d side ws)
      (relay_info inline).
Proof. reflexivity. Qed.

(** ## The emitter theorem

    We start from a validated module in the
    family. The theorem supplies every stage
    from the plan to the accepted table. In
    particular the caller has no obligation to
    supply the missing bound or any permission
    for a later store. *)

Theorem relay_loops_certified : certifies relay_loops certify_relay.
Proof.
  intros md Valid (d & ws & Fits & ->) f [Member|[]] sy.
  injection Member as <-.
  pose proof (result_shape d ws Fits) as Shape.
  set (targets := map (relay_at d) ws) in *.
  set (inline := relay_inline d targets).
  set (side := relay_side d).
  exists (relay_plan d side targets), (relay_rc sy inline),
    (relay_listing inline d side targets), (relay_interface inline),
    (relay_table inline d side (extra_rows d targets)).
  split; [apply relay_lower|].
  split; [exact (relay_context sy d targets Shape)|].
  split; [exact (relay_emitted sy d targets Shape)|].
  split; [exact (relay_compiled sy d targets Shape)|].
  split; [exact (relay_contract sy d targets Shape)|].
  split; [exact (explain_relay_plan _ _ sy _ _ d targets Shape)|].
  rewrite relay_table_graph. exact (relay_table_checked _ _ Valid Shape).
Qed.

Theorem relay_loops_safe md :
  valid md = Some true -> relay_loops md ->
  forall f, In (IFunc f) md ->
  let sy := module_symbols md in
  exists code it, item_code_allocated sy (IFunc f) = Some code /\
    function_interface sy f = Some it /\ safe_entry sy f it code.
Proof. exact (certified_safe _ _ relay_loops_certified md). Qed.


Lemma relay_no_thunks sy d ws : module_thunk_calls sy (relay_module d ws) = [].
Proof.
  unfold module_thunk_calls, relay_module, relay_body, relay_proof.
  destruct (d =? 0).
  all: cbn [relay_loop relay_trip relay_load fn_blocks b_insts flat_map app second_check];
    induction ws; [reflexivity|exact IHws].
Qed.

Theorem relay_output d ws :
  -2147483648 <= d <= 2147483647 ->
  valid (relay_final d ws) = Some true ->
  let targets := map (relay_at d) ws in
  let inline := relay_inline d targets in
  certified_output certify_relay (relay_final d ws) (relay_program d targets)
    (relay_interface inline) (relay_listing inline d (relay_side d) targets).
Proof.
  intros Fits Valid targets inline. pose proof (result_shape d ws Fits) as Shape.
  eapply certified_single; [exact relay_loops_certified|exact Valid| | | |].
  - exists d,ws. now split.
  - exact (relay_compiled _ _ _ Shape).
  - exact (relay_contract _ _ _ Shape).
  - apply relay_no_thunks.
Qed.
