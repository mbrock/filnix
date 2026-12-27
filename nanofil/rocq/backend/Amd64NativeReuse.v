(** Some integer accesses reuse an earlier [[check]] and contain
    no guard of their own. We follow a native execution backwards
    from each attempted memory operand to the register or slot
    that supplied its address. The setup preserves the bytes and
    their mappings, even when the operand faults.

    This argument determines which address the machine tried.
    Permission at that address also depends on the earlier check
    and on what happened between the check and this instruction. *)

From Stdlib Require Import String List ZArith Lia.
From Nanofil Require Import Term Syntax Maps Memory.
From Nanofil Require Validate.
From Backend Require Import Text Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Flow Amd64Procedure Amd64LoopGuard Amd64LoopOperand
  Amd64LoopOperandStep Amd64LoopAttempt Amd64LoopAttemptOperand Amd64LoopAccess
  Amd64StackOperand Amd64Reused Amd64NativeReuseSetup.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Locating the memory instruction

    The stack and register emitters both set up the address
    before preparing the operand. The number of moves depends
    on the homes of the pointer and the stored value. *)

Definition reuse_lines em b i ac :=
  match em with
  | ReuseAllocated rc => reinst_lines rc b (EPlain i (PInst (FReused ac)))
  | ReuseStack cx => inst_lines cx b i (PInst (FReused ac))
  end.

Definition reuse_body em b i ac :=
  match em with
  | ReuseAllocated rc => rraw_access rc b (decimal i) ac
  | ReuseStack cx => EmitInst.raw_access cx b (decimal i) ac
  end.

Definition reuse_moves em ac :=
  match em with
  | ReuseAllocated rc => payload_offset rc ac
  | ReuseStack _ => stack_payload_offset ac
  end.

Definition reuse_offset em p ac :=
  List.length (reuse_setup em p (Fuse.access_offset ac)) + reuse_moves em ac.

(** The emitter also defines a [[cas]] with this setup.
    Current fusion selects reuse only for scalar loads and stores
    and ordinary pointer loads. *)
Lemma reuse_integer_lines em b i ac p z :
  access_place ac = AtValue p -> integer_payload ac = Some z ->
  reuse_lines em b i ac =
    reuse_setup em p (Fuse.access_offset ac) ++ reuse_body em b i ac.
Proof.
  destruct ac as [d k t off place|w off v place| | | |d k t off place e n];
    intros Place Width; try discriminate Width; cbn [access_place] in Place; subst place.
  all: destruct em as [rc|cx].
  all: try solve [cbn [reuse_lines inst_lines access_place]; now rewrite app_assoc].
  all: destruct p as [n'|n'|g]; try reflexivity.
  all: cbn [reuse_lines reinst_lines rpinst_lines access_place reuse_setup reuse_reg].
  all: destruct (nm_find n' (rc_reg rc)); reflexivity.
Qed.

Lemma reuse_payload_layout em b i ac z :
  integer_payload ac = Some z ->
  payload_route_memory z (reuse_moves em ac) (payload_register ac) (reuse_body em b i ac).
Proof.
  destruct em.
  - apply payload_layout_memory.
  - apply stack_payload_layout.
Qed.

(** ## From an attempted instruction to its input

    The instruction counter advances through the address setup
    and the operand moves on every visit. Subtracting their
    lengths gives the input state on this visit, even in a loop. *)

Definition reuse_attempt rt hs entry code s first em ac p z n t :=
  let off := reuse_offset em p ac in
  let pc := first + off in
  let addr := mkAddress (payload_register ac) 0 in
  off <= n /\
  (exists op suffix args,
    nth_error code pc = Some (Ins op suffix args) /\
    decoded_payload (Ins op suffix args) = Some (z,addr) /\
    (accessible z (effective_address addr t) t = false ->
      procedure_step rt (hs n pc) (Ins op suffix args) t = None)) /\
  exists u a,
    arrives rt hs entry code s (n-off) first u /\
    reuse_word rt em p u = Some a /\
    effective_address addr t = raw_address a (Fuse.access_offset ac) /\
    bytes t = bytes u /\ mapped t = mapped u.

Lemma attempt_from_layout rt hs entry code s first em b i ac p z n t :
  reuse_lines em b i ac = reuse_setup em p (Fuse.access_offset ac) ++ reuse_body em b i ac ->
  payload_route_memory z (reuse_moves em ac) (payload_register ac) (reuse_body em b i ac) ->
  placed_at code first (reuse_lines em b i ac) ->
  arrives rt hs entry code s n (first + reuse_offset em p ac) t ->
  reuse_attempt rt hs entry code s first em ac p z n t.
Proof.
  intros Form Layout Here Seen. rewrite Form in Here.
  destruct (placed_split _ _ _ _ Here) as [Setup Body].
  unfold reuse_offset in Seen. rewrite Nat.add_assoc in Seen.
  destruct (arrival_route_memory _ _ _ _ _ _ _ _ _ _ _ _
    Layout Body Seen)
    as (Enough & (op & suffix & args & Line & Decoded) & w & Start & Address & B & M).
  destruct (arrival_reuse_setup _ _ _ _ _ _ _ _ _ _ _ Setup Start)
    as (k & u & a & Time & Earlier & Word & Input & B' & M').
  unfold reuse_attempt, reuse_offset. split; [lia|]. split.
  - exists op,suffix,args. rewrite Nat.add_assoc.
    split; [exact Line|]. split; [exact Decoded|].
    intro Missing.
    destruct (procedure_step _ _ _ _) as [[action v]|] eqn:Step; [|reflexivity].
    pose proof (decoded_payload_accessible _ _ _ _ _ _ _ _ Step Decoded) as Access.
    congruence.
  - exists u,a. split.
    + replace (n - _) with k by lia. exact Earlier.
    + split; [exact Word|]. split; [now rewrite Address, Input|split; congruence].
Qed.

Theorem attempted_reuse rt hs entry code s first em b i ac p z n t :
  access_place ac = AtValue p -> integer_payload ac = Some z ->
  placed_at code first (reuse_lines em b i ac) ->
  arrives rt hs entry code s n (first + reuse_offset em p ac) t ->
  reuse_attempt rt hs entry code s first em ac p z n t.
Proof.
  intros Place Width. apply (attempt_from_layout _ _ _ _ _ _ _ b i).
  - exact (reuse_integer_lines em b i _ _ _ Place Width).
  - exact (reuse_payload_layout em b i ac z Width).
Qed.
