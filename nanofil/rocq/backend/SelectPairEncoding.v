(** A fused comparison can multiply two literals before branching.
    When only the second literal fits an immediate, the emitter gives
    imul just two operands. The object encoder requires three operands
    for an immediate, so a successfully encoded file rules out this case. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Encode Plan Abi Layout Emit Regs Amd64Survives
  Amd64Compiled Amd64StaticUsesLines Amd64EmitSafety Amd64AuditCompiler SelectCompare.
From Backend Require SelectFrameEncoding SelectPairChecks.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma immediate_step st iv :
  let l := ins "imul" "q" [imm iv;reg "rax"] in
  Encode.step reg_table form_table st l = inr (line_text l).
Proof.
  assert (Form : sm_find (Encode.mnemonic "imul" (Some "q")) form_table = Some (FImul W64)) by (vm_compute; reflexivity).
  assert (Args : dec_all reg_table [imm iv; reg "rax"] = Some [PImm iv; PReg (mkreg 0 C64)]) by reflexivity.
  cbv zeta. unfold ins, Encode.step. rewrite Form,Args. reflexivity.
Qed.

(** The product starts the fused jump. Its last line must therefore
    occur in the allocated function and in the encoder's input. *)
Theorem literal_product md os pad obj i f pl rc b eb q half n m cc k y t u :
  force_pieces (module_code_allocated md) = Some os ->
  encode_lines pad (output_lines os) = inl obj ->
  nth_error md i = Some (IFunc f) -> lower_function (module_symbols md) f = Some pl ->
  allocated_context (module_symbols md) f pl = Some rc ->
  nth_error (allocated_blocks pl) b = Some eb ->
  eb_jump eb = EJumpLetCmp q (int_class half) Mul [Const n;Const m] cc k y t u ->
  SelectPairChecks.remaining rc (int_class half) Mul [Const n;Const m].
Proof.
  intros Built Enc At Low C B Jump. apply SelectPairChecks.literal_product. intro X.
  destruct half; [discriminate|]. destruct (integer_immediate false m) as [iv|] eqn:Y; [|reflexivity].
  exfalso. assert (Here : In (ins "imul" "q" [imm iv;reg "rax"]) (output_lines os)).
  { destruct (emitted_function_piece _ _ _ _ Built At) as (p & code & L & Emit & Piece).
    rewrite Low in L. injection L as <-.
    destruct (allocated_body_at _ _ _ _ Emit) as (ctx & tail & Eq & _ & Lines).
    rewrite C in Eq. injection Eq as <-.
    unfold output_lines. apply in_concat. exists code. split.
    - apply in_concat. exists [code]. split; [now apply nth_error_In in Piece|now left].
    - rewrite Lines. apply in_or_app. right. apply in_or_app. left.
      apply nth_error_In in B. clear Lines. induction (allocated_blocks pl) as [|h bs IH]; [contradiction|].
      rewrite emitted_cons. apply in_or_app. destruct B as [<-|B]; [left|right; now apply IH].
      unfold emitted_block. right. apply in_or_app. right. rewrite Jump. cbn [rejump_lines].
      apply in_or_app. left.
      change (In (ins "imul" "q" [imm iv;reg "rax"])
        (SelectMemoryALU.core rc false (SelectMemoryALU.Calc SelectALU.Product) (Const n) (Const m) None)).
      rewrite (SelectPairChecks.short_product rc n m iv X Y). apply in_or_app. right. now left. }
  destruct (SelectFrameEncoding.runs _ _ _ _ Enc Here) as (before & after & Step).
  rewrite immediate_step in Step. discriminate Step.
Qed.
