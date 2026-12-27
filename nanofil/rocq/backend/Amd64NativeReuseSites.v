(** We take an instruction that reuses an earlier [[check]] in
    the plan of a compiled function. We locate its source in the
    final IR and its exact lines in the output. Every attempt at
    its integer operand uses the value selected by the emitter
    plus the signed displacement from the IR. *)

From Stdlib Require Import List ZArith.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout EmitInst Emit Regs Checks Compile
  Amd64Survives Amd64AllocatedChoice Amd64ReusedStack Amd64Compiled
  Amd64LoopGuard Amd64LoopAttempt Amd64LoopOperand Amd64NativeReuseSetup
  Amd64NativeReuse Amd64NativeReusePlan.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The emitter that produced the lines

    The stack emitter uses the slots assigned directly by the
    plan. For the register emitter we obtain a register assignment
    that passed the allocation checks for this function. *)

Definition reuse_emission f pl em :=
  match em with
  | ReuseStack cx => setjmp_func f = true /\ cx = plan_ctx pl
  | ReuseAllocated rc => setjmp_func f = false /\ accepted_homes f pl rc
  end.

Lemma emitted_reuse sy f pl code pb ac :
  lower_function sy f = Some pl ->
  (if setjmp_func f then Some (function_code false pl)
   else function_code_allocated sy f pl) = Some code ->
  In pb (pl_blocks pl) -> In (PInst (FReused ac)) (pb_insts pb) ->
  exists pre em i post,
    reuse_emission f pl em /\
    code = pre ++ reuse_lines em (pb_label pb) i ac ++ post.
Proof.
  intros Lower Emit Block Here.
  destruct (setjmp_func f) eqn:Stack.
  - injection Emit as <-.
    destruct (Amd64ReusedStack.stack_instruction _ _ _ Block Here) as (i & pre & post & Code).
    exists pre,(ReuseStack (plan_ctx pl)),i,post. exact (conj (conj Stack eq_refl) Code).
  - set (reads := plan_read_counts_acc (pl_blocks pl) nm_empty).
    destruct (kept_reused_instruction reads pb ac Here) as (i & Name & Inst).
    pose proof (selected_block_in _ _ Block) as Selected.
    destruct (accepted_instruction _ _ _ _ _ _ Lower Emit Selected Inst)
      as (rc & pre & post & Lines & Homes & _).
    exists pre,(ReuseAllocated rc),i,post. split; [exact (conj Stack Homes)|].
    fold reads in Lines. now rewrite Name in Lines.
Qed.

(** ## Each attempt in an emitted function

    The function's position selects the corresponding output piece.
    We fix the machine instructions before choosing a runtime,
    entry label, input state or particular visit to an operand. *)

Definition reuse_implementation f pl code pb ac :=
  exists p pre em i post,
    access_place ac = AtValue p /\ reusable_kind ac /\
    (-2147483648 <= Fuse.access_offset ac <= 2147483647)%Z /\
    reuse_origin f pb ac p /\ reuse_emission f pl em /\
    code = pre ++ reuse_lines em (pb_label pb) i ac ++ post /\
    forall rt hs entry s z n t,
      let first := List.length pre in
      let pc := first + reuse_offset em p ac in
      integer_payload ac = Some z ->
      arrives rt hs entry code s n pc t ->
      reuse_attempt rt hs entry code s first em ac p z n t.

Definition native_reuses md outputs :=
  forall ordinal f,
    let sy := module_symbols md in
    nth_error md ordinal = Some (IFunc f) ->
    exists pl code,
      nth_error outputs ordinal = Some [code] /\
      lower_function sy f = Some pl /\
      (if setjmp_func f then Some (function_code false pl)
       else function_code_allocated sy f pl) = Some code /\
      forall pb ac, In pb (pl_blocks pl) -> In (PInst (FReused ac)) (pb_insts pb) ->
        reuse_implementation f pl code pb ac.

Theorem emitted_reuses md outputs :
  force_pieces (module_code_allocated md) = Some outputs ->
  native_reuses md outputs.
Proof.
  intros Forced ordinal f sy Item.
  destruct (emitted_function_piece _ _ _ _ Forced Item) as (pl & code & Lower & Emit & Piece).
  exists pl,code. split; [exact Piece|]. split; [exact Lower|]. split; [exact Emit|].
  intros pb ac Block Here.
  destruct (planned_reuse _ _ _ _ _ Lower Block Here) as (p & Place & Kind & Off & Origin).
  destruct (emitted_reuse _ _ _ _ _ _ Lower Emit Block Here) as (pre & em & i & post & Use & Code).
  exists p,pre,em,i,post. split; [exact Place|]. split; [exact Kind|]. split; [exact Off|].
  split; [exact Origin|]. split; [exact Use|]. split; [exact Code|].
  intros rt hs entry s z n t first pc Width Seen.
  eapply attempted_reuse; [exact Place|exact Width| |exact Seen].
  rewrite Code. apply placed_in_piece.
Qed.
