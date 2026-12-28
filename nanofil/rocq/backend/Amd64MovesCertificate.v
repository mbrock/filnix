(** The allocated compiler produces a certificate for
    every validated sequence of word moves in our family.
    The guard establishes the span. Neither the producer
    nor the theorem asks the caller for a permission,
    a register assignment or a successful compilation.

    The functions begin by copying a word between two
    offsets. They can then load and store any number
    of words. The source and destination may overlap. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse Abi Layout Emit Regs Amd64Machine
  Amd64AuditClaims Amd64AuditABIRun Amd64AuditInterface Amd64AuditSafety
  Amd64Survives Amd64StaticUsesLines Amd64ByteFamily
  Amd64EmitSafety Amd64EmitBounds Amd64EmitPair
  Amd64WordMoves Amd64MovesFuse Amd64MovesPlan Amd64MovesBlocks Amd64MovesCode
  Amd64EmitLocal Amd64EmitChain Amd64EmitWordRun Amd64EmitBuffer Amd64MovesSupport
  Amd64PatchBody Amd64PatchCode Amd64PatchEntry Amd64PatchStore Amd64PatchPath Amd64PatchCertificate.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition explain_move_block rc blocks :=
  match blocks with
  | [mkEBlock _ [] (EPlain _ (PInst (FFused (Check 0 n Write 1)
        (ATouch (AtValue (Tmp src))))) :: rest)
        (EJumpPlain (PReturnVoid Registers))] =>
      if in_r10 rc src then
        option_map (buffer_table n) (explain_steps rc after_null (between_fields n) rest)
      else None
  | _ => None
  end.

Definition certify_moves (_ : Syntax.module) (_ : func) pl rc (_ : list line) (_ : interface) :=
  explain_move_block rc (allocated_blocks pl).

Definition move_table n ms := buffer_table n (move_steps n after_null ms).

Lemma explain_move_plan md f sy code it n ms :
  certify_moves md f (move_plan n ms) (move_rc sy false) code it = Some (move_table n ms).
Proof.
  unfold certify_moves. rewrite move_selected.
  cbn [move_eblocks move_instructions move_check Amd64PatchFuse.patch_pointer explain_move_block].
  now rewrite explain_moves.
Qed.

Lemma no_move_label target ms :
  skips_label target (flat_map move_lines ms) = true.
Proof.
  induction ms as [|[[] z] ms IH]; [reflexivity|exact IH|exact IH].
Qed.

Theorem move_table_checked n s d ms :
  move_bounds n s d ms -> n <= 2147483647 ->
  abi_table patch_bounds_abi (move_listing n (moves s d ms)) patch_entry patch_cx
    (move_table n (moves s d ms)) = true.
Proof.
  intros Valid Size. apply buffer_checked.
  - apply no_move_label.
  - apply steps_size.
  - intros table code Here Handler.
    eapply segment_weaken; [|apply (finish_fields n)].
    exact (proj2 (guarded_moves (module_symbols (move_module n s d ms))
      code table buffer_pc n s d ms Valid Size Here Handler)).
Qed.

(** ## The compiler theorem

    We follow one validated module through the emitter.
    The ordinary checker accepts the proposed table for
    the exact listing. Its soundness theorem then covers
    every reached memory operand at the fast entry. *)

Theorem moves_certified : certifies word_moves certify_moves.
Proof.
  intros md Valid (n & s & d & ms & Size & ->) f [Member|[]] sy.
  injection Member as <-.
  exists (move_plan n (moves s d ms)), (move_rc sy false),
    (move_listing n (moves s d ms)), patch_interface, (move_table n (moves s d ms)).
  split; [now apply moves_lower|].
  split; [apply moves_context|].
  split; [apply moves_emitted|].
  split; [now apply moves_compiled|].
  split; [now apply move_contract|].
  split; [apply explain_move_plan|].
  apply move_table_checked; [now apply moves_bounded|exact Size].
Qed.

Theorem word_moves_safe md :
  valid md = Some true -> word_moves md ->
  forall f, In (IFunc f) md ->
  let sy := module_symbols md in
  exists code it, item_code_allocated sy (IFunc f) = Some code /\
    function_interface sy f = Some it /\ safe_entry sy f it code.
Proof. exact (certified_safe _ _ moves_certified md). Qed.
