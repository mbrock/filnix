(** A faulting integer instruction has a memory operand even
    though it produces no trace event. We locate that operand
    after the moves that supply a store or prepare a [[cas]].
    Then we follow the address back to the [[check]] that
    admitted this attempt. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Checks Amd64Flow Amd64Guarded Amd64Gimso Amd64ReusedCheck
  Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopOperand Amd64LoopOperandStep
  Amd64LoopAccess Amd64NativePolicy Amd64LoopAttempt.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Moves before the operand

    The machine may load other values from the stack before
    reaching the instruction that touches the object. If a
    stack load had faulted, we could not have reached that
    instruction on this visit. *)

Lemma arrival_path_memory rt hs entry code s r moves last pc n v :
  address_path r moves last -> memory_path moves ->
  placed_at code pc moves ->
  arrives rt hs entry code s n (pc + List.length moves) v ->
  exists k u, n = k + List.length moves /\ arrives rt hs entry code s k pc u /\
    get_reg S64 last v = get_reg S64 r u /\ bytes v = bytes u /\ mapped v = mapped u.
Proof.
  intro Path. revert pc.
  induction Path as [r|r mid last op suffix args moves Step Tail IH]; intros pc Keep Here Seen.
  - rewrite Nat.add_0_r in Seen. exists n,v.
    split; [now rewrite Nat.add_0_r|]. now repeat split.
  - apply Forall_cons_iff in Keep. destruct Keep as [Head Rest].
    destruct (placed_tail _ _ _ _ Here) as [Line Suffix].
    cbn [List.length] in Seen. rewrite Nat.add_succ_r, <- Nat.add_succ_l in Seen.
    destruct (IH _ Rest Suffix Seen) as (k & w & Count & At & Address & B & M).
    destruct (arrives_predecessor _ _ _ _ _ _ _ _ _ _ _ At Line)
      as (j & u & -> & Prior & Go).
    exists j,u. split; [cbn; lia|]. split; [exact Prior|].
    split; [rewrite Address; exact (Step _ _ _ _ Go)|].
    rewrite B, M. exact (Head _ _ _ _ Go).
Qed.

(** Both emitters can use this argument. They may choose
    different moves before the operand, but those moves
    preserve the contents and the mapping of every byte. *)
Lemma arrival_route_memory rt hs entry code s pc body offset base z n v :
  let addr := mkAddress base 0 in
  payload_route_memory z offset base body ->
  placed_at code pc body ->
  arrives rt hs entry code s n (pc + offset) v ->
  offset <= n /\
  (exists op suffix args,
    nth_error code (pc + offset) = Some (Ins op suffix args) /\
    decoded_payload (Ins op suffix args) = Some (z,addr)) /\
  exists u, arrives rt hs entry code s (n-offset) pc u /\
    effective_address addr v = get_reg S64 RAX u /\ bytes v = bytes u /\ mapped v = mapped u.
Proof.
  intros addr Route Here Seen.
  destruct Route
    as (moves & op & suffix & args & rest & Body & Count & Path & Keep & Decoded).
  rewrite Body in Here.
  assert (Prefix : placed_at code pc moves).
  { intros i l Line. apply Here. rewrite nth_error_app1; [exact Line|].
    apply nth_error_Some. now rewrite Line. }
  rewrite <- Count in Seen.
  destruct (arrival_path_memory _ _ _ _ _ _ _ _ _ _ _ Path Keep Prefix Seen)
    as (k & u & Len & At & Eq & Memory).
  split; [lia|]. split.
  - exists op,suffix,args. split; [|exact Decoded]. apply Here.
    rewrite <- Count, nth_error_app2 by lia. now rewrite Nat.sub_diag.
  - exists u. split.
    + replace (n-offset) with k; [exact At|lia].
    + split; [|exact Memory]. unfold effective_address, addr. cbn [address_base address_displacement].
      rewrite Z.add_0_r, Eq. apply wrap_small, get_reg_range.
Qed.

Theorem arrival_payload rt hs entry code s pc rc b index ac z n v :
  let offset := payload_offset rc ac in
  let addr := mkAddress (payload_register ac) 0 in
  integer_payload ac = Some z ->
  placed_at code pc (rraw_access rc b index ac) ->
  arrives rt hs entry code s n (pc + offset) v ->
  offset <= n /\
  (exists op suffix args,
    nth_error code (pc + offset) = Some (Ins op suffix args) /\
    decoded_payload (Ins op suffix args) = Some (z,addr)) /\
  exists u, arrives rt hs entry code s (operand_tick n rc ac) pc u /\
    effective_address addr v = get_reg S64 RAX u.
Proof.
  intros offset addr Width Here Seen.
  destruct (arrival_route_memory _ _ _ _ _ _ _ _ _ _ _ _
    (payload_layout_memory rc b index ac z Width) Here Seen)
    as (Count & Line & u & At & Address & _).
  split; [exact Count|]. split; [exact Line|]. exists u. auto.
Qed.

(** ## The attempted operation

    We recover the states on both sides of the guard and
    the exact operand that the processor tries to access.
    The native tests hold regardless of the mapping at that
    address. If the guard represents an IR check, the IR also
    permits this operand at this address. *)

Theorem attempted_integer_access rt hs entry code s pc rc b index ac z n v
    side size rights al x need :
  let prefix := guard_lines (rc_cx rc) side size rights al in
  let body := rraw_access rc b index ac in
  let first := pc + List.length prefix in
  let pos := first + payload_offset rc ac in
  let k := operand_tick n rc ac in
  let begin := guard_start k prefix in
  let addr := mkAddress (payload_register ac) 0 in
  let size' := Z.of_nat (size_bytes z) in
  let align := snd (Validate.access_size_align x) in
  integer_payload ac = Some z -> integer_kind ac = Some (x,need) ->
  supported_check size al -> covers_operand x need size rights al ->
  placed_at code pc prefix -> placed_at code first body ->
  arrives rt hs entry code s n pos v ->
  n = begin + List.length prefix + payload_offset rc ac /\
  (exists op suffix args,
    nth_error code pos = Some (Ins op suffix args) /\
    decoded_payload (Ins op suffix args) = Some (z,addr) /\
    (accessible z (effective_address addr v) v = false ->
     procedure_step rt (hs n pos) (Ins op suffix args) v = None)) /\
  exists u w,
    arrives rt hs entry code s begin pc u /\
    run_flow rt (flags_from hs begin pc) prefix u = Some (None,w,[]) /\
    arrives rt hs entry code s k first w /\
    effective_address addr v = get_reg S64 RAX w /\
    native_policy w side size' need align /\
    forall failure m a base c,
      guarded rt (flags_from hs begin pc) u prefix body failure m a base c size rights al x need ->
      effective_address addr v = a /\ access_res m a c size rights al = Some ok /\
      access_res m (effective_address addr v) c size' need align = Some ok.
Proof.
  intros prefix body first pos k begin addr size' align Width Kind Span Cover Header Raw Seen.
  destruct (arrival_payload _ _ _ _ _ _ _ _ _ _ _ _ _ Width Raw Seen)
    as (Enough & (op & suffix & args & Line & Decoded) & w & Start & Address).
  destruct (arrival_guard _ _ _ _ _ _ _ _ _ _ _ _ _ Header Start)
    as (GuardSize & u & At & Flow).
  split.
  - unfold begin, guard_start, k, operand_tick, prefix in *; lia.
  - split.
    + exists op,suffix,args. split; [exact Line|]. split; [exact Decoded|].
      intro Unmapped.
      destruct (procedure_step rt (hs n pos) (Ins op suffix args) v) as [[action t]|] eqn:Step;
        [|reflexivity].
      pose proof (decoded_payload_accessible _ _ _ _ _ _ _ _ Step Decoded) as Mapped.
      fold addr in Mapped. congruence.
    + exists u,w. split; [exact At|]. split; [exact Flow|]. split; [exact Start|].
      split; [exact Address|]. unfold size', align.
      rewrite <- (payload_width _ _ _ _ Kind Width). split.
      * destruct (native_guard_passed _ _ _ _ _ _ _ _ _ _ Span Flow)
          as (_ & _ & _ & Policy). exact (native_policy_covers _ _ _ _ _ _ _ Cover Policy).
      * intros failure m a base c Guard.
        destruct (fallthrough_authorized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Guard Flow)
          as (_ & A & _ & Pass & Auth).
        fold addr in Address. rewrite Address. split; [exact A|]. split; [exact Pass|].
        unfold authorized in Auth. destruct (Validate.access_size_align x). exact Auth.
Qed.
