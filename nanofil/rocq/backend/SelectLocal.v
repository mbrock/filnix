(** A local call can run out of stack. The caller must still have
    room for the return address and the callee's saved frame pointer.
    The callee checks the rest of the frame before it uses any slot. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64AuditWorld Amd64AuditInterface Amd64AuditCompiler Amd64Compiled Amd64File
  Located LocatedAllocation Gimso SelectRep SelectStack SelectEntry SelectCall.
From Backend Require SelectPoll.
Import ListNotations.
Local Open Scope Z_scope.

(** The outer caller lends a single mapped stack interval. Every
    nested entry inherits the part below its own return address. *)
Lemma nested_backing md c cs entry links w : FileCall.ready md c ->
  chain md (call_machine c) cs entry entry links -> initial w = entry -> backed c entry ->
  sp w + 8 <= size_modulus S64 /\ thread w + 24 <= size_modulus S64 /\
  backing (limit (initial w) - 16) w.
Proof.
  intros [(_ & spec & outer & _ & _ & _ & Init & (Layout & _ & _ & Apart & Map) & _) _]
    Chain Start Back.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (Bound & Limit & Thread).
  pose proof (call_top _ _ Layout) as High. pose proof (call_thread_top _ _ Layout) as Top.
  unfold backing,sp,thread in *. rewrite Start. rewrite <- Init in High,Top,Apart,Map.
  fold (stack entry) (tls entry) in *. fold (stack (call_machine c)) (tls (call_machine c)) in *.
  split; [lia|]. split; [lia|]. split; [lia|]. intros x X.
  rewrite Back; [apply Map; lia|]. destruct X; [apply SelectPoll.lent_stack; lia|right; lia].
Qed.

(** An integer argument does not occupy a root register. Even with
    the stack pointer just below the limit, the subtraction cannot
    wrap. Only the successful comparison establishes placement. *)
Lemma scalar_placement md c cs entry links w f spec rc : FileCall.ready md c ->
  chain md (call_machine c) cs entry entry links -> initial w = entry -> backed c entry ->
  In (IFunc f) md -> function_interface (Abi.module_symbols md) f = Some spec ->
  bounds spec = CallBounds (depth rc + 8 + 16) [] -> 0 <= depth rc ->
  limit entry - 8 <= stack entry -> stack entry mod 16 = 8 ->
  depth rc + 8 <= sp w /\ limit (initial w) - 8 <= sp w /\
  sp w + 8 <= size_modulus S64 /\ thread w + 24 <= size_modulus S64 /\
  backing (limit (initial w) - 16) w /\
  (limit (initial w) < sp w - 8 - depth rc -> placed_call (bounds spec) w).
Proof.
  intros Ready Chain Start Back Member Spec Size Pos Room Align.
  destruct (nested_backing _ _ _ _ _ _ Ready Chain Start Back) as (Top & High & Map).
  pose proof (proj2 (proj2 Ready) f spec Member Spec) as Reserve. rewrite Size in Reserve.
  cbn [stack_depth] in Reserve. destruct (chain_bounds _ _ _ _ _ _ Chain) as (_ & Limit & _).
  change (stack (initial w) + 8 <= size_modulus S64) in Top.
  unfold sp. rewrite Start in Top |- *. fold (stack entry).
  split; [lia|]. split; [exact Room|]. split; [exact Top|]. split; [exact High|].
  rewrite <- Start. split; [exact Map|]. intro Fits. rewrite Size.
  destruct Map as [Apart _]. unfold sp in Apart. rewrite Start in Apart,Fits.
  constructor; cbn [stack_depth root_registers]; unfold sp; rewrite ?Start; fold (stack entry) in *;
    try assumption; try lia. intros r H. contradiction.
Qed.
