(** A reused integer operand has no adjacent guard. We combine
    the earlier native checks with the moves and the transfer at
    the current visit. The result gives bounds and effects for
    the actual operand, including a fault on an unmapped byte.

    We state the link between visits explicitly. The source of
    the pointer must still yield the word that the earlier check
    used. The runtime must also preserve the object's header
    until this use. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Flow Amd64Procedure Amd64LoopGuard Amd64LoopOperand
  Amd64LoopAttempt Amd64LoopAccess Amd64StackOperand Amd64NativeHeader Amd64NativeRenew
  Amd64NativeOperand Amd64NativeTransfer Amd64NativeTransferStack
  Amd64NativeReuseSetup Amd64NativeReuse Amd64NativeReusePolicy.
From Backend Require Fuse.
Local Open Scope nat_scope.

(** ## Evidence at the beginning of the access

    We follow an earlier guard on the same execution. The
    validator's coverage test relates the instruction to the
    span that guard checked, including the offset, alignment
    and write permission. *)

Definition earlier_guard rt hs entry code s tick u a raw q old :=
  exists k lo hi r al,
    k < tick /\
    guarded_history rt hs entry code s k old (hi-lo)%Z r al /\
    Validate.covered_access raw q lo hi r al = true /\
    (16 <= get_reg S64 RCX old)%Z /\
    get_reg S64 RAX old = raw_address a lo /\
    header_preserved old u.

Lemma earlier_tests rt hs entry code s tick u a raw q old x off need :
  earlier_guard rt hs entry code s tick u a raw q old ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  operand_tests (reloaded_pair old u (raw_address a off)) None x need.
Proof.
  intros (k & lo & hi & r & al & Before & History & Use & Base & Address & Keep) Raw.
  destruct (history_policy _ _ _ _ _ _ _ _ _ _ History) as [_ Pass].
  exact (covered_policy _ _ _ _ _ _ _ _ _ _ _ _ Raw Use Pass Base Address Keep).
Qed.

Local Lemma read_at_offset em b i ac p x z :
  access_place ac = AtValue p ->
  integer_kind ac = Some (x,Read) -> integer_payload ac = Some z ->
  reads_operand (reuse_lines em b i ac) (reuse_offset em p ac).
Proof.
  intros Place Kind Width.
  assert (Read : reads_operand (reuse_body em b i ac) (reuse_moves em ac)).
  { destruct em; [eapply allocated_read_operand|eapply stack_read_operand]; eauto. }
  destruct Read as (l & At & Read). exists l. split; [|exact Read].
  rewrite (reuse_integer_lines _ _ _ _ _ _ Place Width).
  unfold reuse_offset. rewrite nth_error_app2 by lia.
  now rewrite Nat.add_comm, Nat.add_sub.
Qed.

(** ## The memory instruction

    The destination register can differ from the one used
    at the check. We follow the address through the moves,
    then apply the same instruction theorem as for a load
    or store with an adjacent guard. *)

Definition authorized_reuse rt hs entry code s first em ac p x need raw q z n t :=
  let off := reuse_offset em p ac in
  let pc := first + off in
  let addr := mkAddress (payload_register ac) 0 in
  exists u a l,
    arrives rt hs entry code s (n-off) first u /\
    reuse_word rt em p u = Some a /\
    nth_error code pc = Some l /\
    effective_address addr t = raw_address a (Fuse.access_offset ac) /\
    forall old,
      earlier_guard rt hs entry code s (n-off) u a raw q old ->
      let pair := reloaded_pair old u (raw_address a (Fuse.access_offset ac)) in
      full_transfer rt (hs n pc) l pair t z addr need (snd (Validate.access_size_align x)).

Theorem reused_transfer rt hs entry code s first em b i ac p x need raw q z n t :
  access_place ac = AtValue p ->
  Fuse.proven_access Fuse.Heap raw q (AtValue p) = Some ac ->
  Validate.raw_access raw = Some (q,x,Fuse.access_offset ac,need) ->
  integer_payload ac = Some z ->
  placed_at code first (reuse_lines em b i ac) ->
  arrives rt hs entry code s n (first + reuse_offset em p ac) t ->
  authorized_reuse rt hs entry code s first em ac p x need raw q z n t.
Proof.
  intros Place Selected Raw Width Lines Seen.
  destruct (attempted_reuse _ _ _ _ _ _ _ _ _ _ _ _ _ _ Place Width Lines Seen) as
    (Count & (op & suffix & args & Line & Decoded & _) & u & a & At & Word & Address & Bytes & Map).
  pose proof (selected_kind _ _ _ _ _ _ _ _ Selected Raw Width) as Kind.
  exists u,a,(Ins op suffix args). split; [exact At|]. split; [exact Word|].
  split; [exact Line|]. split; [exact Address|]. intros old Prior pair.
  apply full_transfer_decoded; [exact Decoded| | |exact Bytes|exact Map|].
  - intros ->. destruct (read_at_offset em b i _ _ _ _ Place Kind Width)
      as (l & AtLine & Read).
    pose proof (Lines _ _ AtLine) as Here. rewrite Line in Here. now injection Here as <-.
  - unfold pair. rewrite Address, reloaded_address.
    unfold raw_address. symmetry. apply Z.mod_mod. lia.
  - rewrite <- (payload_width _ _ _ _ Kind Width).
    exact (earlier_tests _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prior Raw).
Qed.
