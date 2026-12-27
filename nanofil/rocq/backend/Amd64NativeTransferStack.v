(** The stack emitter loads every store operand into a register.
    We follow the address through those moves, including both
    inputs to a locked [[cas|compare-and-exchange]]. This gives
    the same bounds on attempted reads and writes in a function
    with a nonlocal return as in an allocated function. *)

From Stdlib Require Import List ZArith.
From Nanofil Require Import Syntax Values Memory.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Layout EmitInst Amd64RawLoad Amd64LoopGuard
  Amd64LoopOperand Amd64LoopAccess Amd64NativeCompilation Amd64StackOperand
  Amd64NativeTransfer.
Local Open Scope nat_scope.

(** ## Integer operands on the stack path

    A load always uses a scratch register here. The first
    instruction reads the object and a later one writes the
    result to the stack. Only the first touches the object. *)

Lemma stack_read_operand cx b index ac x z :
  integer_kind ac = Some (x,Read) -> integer_payload ac = Some z ->
  reads_operand (EmitInst.raw_access cx b index ac) (stack_payload_offset ac).
Proof.
  destruct ac as [d k t off p| | | | |]; try discriminate.
  intros _ Width. unfold reads_operand.
  destruct t as [| | | |[]], k; cbn [integer_payload integer_load] in Width;
    try discriminate; eexists; split; reflexivity.
Qed.

Theorem stack_full_attempt_safe rt hs entry code s first x need cx b index ac raw q v :
  Fuse.proven_access Fuse.Heap raw q (AtValue v) = Some ac ->
  Validate.raw_access raw = Some (q,x,0%Z,need) ->
  placed_at code first (EmitInst.raw_access cx b index ac) ->
  tested_entry rt hs entry code s first None x need ->
  full_attempts rt hs entry code s first (stack_payload_offset ac) ac x need.
Proof.
  intros Selected Raw Body Entry.
  eapply full_route_transfer; [apply stack_payload_layout| | |exact Body|exact Entry].
  - intros z Width. exact (selected_kind _ _ _ _ _ _ _ _ Selected Raw Width).
  - intros z Width Reading. subst need.
    exact (stack_read_operand _ _ _ _ _ _ (selected_kind _ _ _ _ _ _ _ _ Selected Raw Width) Width).
Qed.
