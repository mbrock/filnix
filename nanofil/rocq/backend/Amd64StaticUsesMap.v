(** We compute where a [[raw-access|raw access]] begins in
    the assembly of a function from its block ordinal and
    its index in that block. The lookup follows the same
    occurrence through fusion, lowering and register allocation.
    It never searches the output for matching instructions.

    The result is a line index in the procedure model. For an
    access that shares a check with a preceding pointer
    calculation, the returned lines include that calculation. *)

From Stdlib Require Import List ZArith.
From Nanofil Require Import Term Maps Syntax.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Abi Layout EmitInst Emit Regs Compile
  Amd64SelectedAccess Amd64AllocatedChoice Amd64Compiled Amd64LoopGuard Amd64LoopAttempt
  Amd64ReusePosition Amd64StaticUsesIndex Amd64StaticUsesSelect Amd64StaticUsesLines.
Import ListNotations.
Local Open Scope list_scope.

(** ## Computing the line index

    The stack emitter uses the index in the plan directly.
    In an allocated function the second index of a combined
    instruction names the access. The prefix also accounts
    for private entries and the selected frame layout. *)

Definition located_lines sy f pl ordinal k : option (nat * list line) :=
  match nth_error (fn_blocks f) ordinal, nth_error (pl_blocks pl) ordinal with
  | Some b, Some pb =>
      let j := plan_index (b_insts b) k in
      if setjmp_func f then
        match nth_error (pb_insts pb) j with
        | Some pi =>
            Some (length (stack_prefix pl ordinal pb j),
                  inst_lines (plan_ctx pl) (pb_label pb) (Z.of_nat j) pi)
        | None => None
        end
      else
        match allocated_context sy f pl with
        | None => None
        | Some rc =>
            let eb := build_eblock (plan_reads pl) pb in
            let before := before_index (Z.of_nat j) (eb_insts eb) in
            match nth_error (eb_insts eb) (length before) with
            | None => None
            | Some ei =>
                Some (length (allocated_prefix_at f pl rc ordinal eb j),
                      reinst_lines rc (eb_label eb) ei)
            end
        end
  | _, _ => None
  end.

Definition selected_lines sy f pl pb j fi body :=
  let lab := pb_label pb in
  if setjmp_func f then
    body = inst_lines (plan_ctx pl) lab (Z.of_nat j) (PInst fi)
  else
    exists rc ei,
      allocated_context sy f pl = Some rc /\ accepted_homes f pl rc /\
      last_index ei = Z.of_nat j /\
      chosen_access (plan_reads pl) (pb_insts pb) fi ei /\
      body = reinst_lines rc lab ei.

(** ## The lines that the compiler placed at this index

    We identify the plan instruction by its ordinal within
    the block. The lookup also fixes the machine instruction
    sequence and its position before we choose an execution. *)

Definition positioned_use sy md f pl code ordinal b k raw q :=
  let j := plan_index (b_insts b) k in
  exists pb fi pc body,
    nth_error (pl_blocks pl) ordinal = Some pb /\ pb_label pb = b_label b /\
    nth_error (pb_insts pb) j = Some (PInst fi) /\ fused_use md f b k raw q fi /\
    located_lines sy f pl ordinal k = Some (pc,body) /\
    selected_lines sy f pl pb j fi body /\
    placed_at code pc body.

Theorem indexed_native_use sy md f pl code ordinal b k raw rest q x off need :
  Validate.valid md = Some true -> In (IFunc f) md ->
  nth_error (fn_blocks f) ordinal = Some b ->
  skipn k (b_insts b) = raw :: rest ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  lower_function sy f = Some pl ->
  (if setjmp_func f then Some (Emit.function_code false pl) else function_code_allocated sy f pl)
    = Some code ->
  positioned_use sy md f pl code ordinal b k raw q.
Proof.
  intros Valid Fn Block Here Raw Lower Emit.
  destruct (indexed_use _ _ _ _ _ _ _ _ _ _ _ _ _ Valid Fn Block Here Raw Lower)
    as (pb & fi & Plan & Label & At & Use).
  assert (Access : access_instruction fi).
  { unfold fused_use in Use. destruct (pending_check _ _).
    - destruct Use as (c & ac & -> & _). exact I.
    - destruct Use as (live & fa & ac & _ & _ & -> & _). exact I. }
  unfold positioned_use. cbn zeta. exists pb,fi.
  unfold located_lines, selected_lines. rewrite Block, Plan.
  set (j := plan_index (b_insts b) k) in *.
  destruct (setjmp_func f) eqn:Stack.
  - destruct (stack_lines_at _ _ _ _ _ Plan At) as (post & Code).
    assert (Eq : Emit.function_code false pl = code) by congruence.
    subst code.
    rewrite At. eexists _, _.
    split; [reflexivity|]. split; [exact Label|]. split; [reflexivity|]. split; [exact Use|].
    split; [reflexivity|]. split; [reflexivity|]. rewrite Code. apply placed_in_piece.
  - destruct (allocated_lines_at _ _ _ _ _ _ _ _ Lower Emit Plan Access At)
      as (rc & ei & post & Context & Homes & Name & Id & Pick & Found & Code).
    rewrite Context, Found. eexists _, _.
    split; [reflexivity|]. split; [exact Label|]. split; [exact At|]. split; [exact Use|].
    split; [reflexivity|]. split.
    + exists rc,ei. split; [reflexivity|]. split; [exact Homes|].
      split; [exact Id|]. split; [exact Pick|]. now rewrite Name.
    + rewrite Code. apply placed_in_piece.
Qed.

(** Both function and block ordinals refer to the unmodified
    final IR. No interpretation of that module is needed to
    locate a use. *)
Definition positioned_functions md outputs :=
  forall item f,
    let sy := module_symbols md in
    nth_error md item = Some (IFunc f) ->
    exists pl code,
      nth_error outputs item = Some [code] /\
      lower_function sy f = Some pl /\
      (if setjmp_func f then Some (Emit.function_code false pl)
       else function_code_allocated sy f pl) = Some code /\
      forall ordinal b k raw rest q x off need,
        nth_error (fn_blocks f) ordinal = Some b ->
        skipn k (b_insts b) = raw :: rest ->
        Validate.raw_access raw = Some (q,x,off,need) ->
        positioned_use sy md f pl code ordinal b k raw q.

Theorem validated_positions md outputs :
  Validate.valid md = Some true ->
  force_pieces (module_code_allocated md) = Some outputs ->
  positioned_functions md outputs.
Proof.
  intros Valid Forced item f sy Item.
  destruct (emitted_function_piece _ _ _ _ Forced Item) as (pl & code & Lower & Emit & Piece).
  exists pl,code. split; [exact Piece|]. split; [exact Lower|]. split; [exact Emit|].
  intros ordinal b k raw rest q x off need Block Here Raw.
  exact (indexed_native_use sy md f pl code ordinal b k raw rest q x off need
    Valid (nth_error_In _ _ Item) Block Here Raw Lower Emit).
Qed.
