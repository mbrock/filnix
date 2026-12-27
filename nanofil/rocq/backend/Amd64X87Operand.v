(** We trace the effective address of a long double through
    the instructions that push its value. This covers the
    attempt to transfer it even if one of the ten bytes is
    missing. The transfer can also fail because the modeled
    x87 stack is full or empty. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Validate.
From Backend Require Import Text Asm Plan Abi Layout EmitOps EmitInst Regs Amd64Word
  Amd64Memory Amd64Machine Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Procedure
  Amd64Reload Amd64ProcedureFlow Amd64LoopGuard Amd64LoopAttempt Amd64X87
  Amd64NativeReuseSetup Amd64LocalAccessKinds Amd64StaticUsesMappedX87 Amd64X87Setup
  Amd64NativePolicy Amd64NativeOperand Amd64NativeHeader Amd64NativeCompilation
  Amd64NativeReuse Amd64NativeReusePolicy Amd64StaticUsesHistory.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The transfer at the operand

    A load adds an element to the x87 stack. A store pops
    just the element that its setup pushed. Every successful
    store changes only bytes in the selected ten-byte range. *)

Definition extended_effect v t need p :=
  mapped t = mapped v /\ regs t = regs v /\ flags t = flags v /\
  match need with
  | Read => bytes t = bytes v /\ x87 t = read_bytes 10 (bytes v) p :: x87 v
  | Write => exists word, x87 v = word :: x87 t /\
      bytes t = write_bytes 10 (bytes v) p word /\
      read_bytes 10 (bytes t) p = word mod 2 ^ 80
  end.

Definition extended_transfer rt h v need p :=
  let l := local_extended_line need in
  effective_address (mkAddress RAX 0) v = p /\
  (x87_mapped p v = false -> procedure_step rt h l v = None) /\
  forall act t, procedure_step rt h l v = Some (act,t) ->
    x87_mapped p v = true /\ act = Continue None /\
    extended_effect v t need p /\
    forall a, a < p \/ p + 10 <= a -> bytes t a = bytes v a.

Theorem extended_step rt h v need :
  extended_transfer rt h v need (get_reg S64 RAX v).
Proof.
  assert (Address : effective_address (mkAddress RAX 0) v = get_reg S64 RAX v).
  { unfold effective_address. rewrite Z.add_0_r. apply wrap_wrap. }
  split; [exact Address|]. rewrite <- Address.
  split.
  { destruct need; [apply (x87_unmapped _ _ false 0 "rax" (mkAddress RAX 0) v eq_refl)|
      apply (x87_unmapped _ _ true 0 "rax" (mkAddress RAX 0) v eq_refl)]. }
  intros act t Step. destruct need.
  - apply (fldt_ok rt h 0 "rax" (mkAddress RAX 0) _ _ _ eq_refl) in Step.
    destruct Step as (Mapped & _ & -> & ->). split; [exact Mapped|]. repeat split.
  - destruct (fstpt_frame rt h 0 "rax" (mkAddress RAX 0) _ _ _ eq_refl Step)
      as (R & F & M & Bytes & Result).
    apply (fstpt_ok rt h 0 "rax" (mkAddress RAX 0) _ _ _ eq_refl) in Step.
    destruct Step as (Mapped & -> & _). split; [exact Mapped|]. split; [reflexivity|].
    split; [exact (conj M (conj R (conj F Result)))|exact Bytes].
Qed.

(** ## Evidence for the ten bytes

    A paired access uses the address in the guard's accumulator.
    A reused access computes the address again. In that case
    we put the earlier lower bound and the current address
    together to describe the permission. *)

Definition extended_attempt rt h w em ac u v side need :=
  let p := get_reg S64 RAX v in
  bytes u = bytes w /\ mapped u = mapped w /\
  extended_ready em ac u v /\
  p = get_reg S64 RAX w /\ native_policy w side 10 need 8 /\
  extended_transfer rt h v need p /\
  (side = None -> forall off, 0 <= off < 10 ->
    wrap S64 (p + off) = p + off /\
    get_reg S64 RCX w <= p + off <
      read_at S64 (bytes w) (effective_address (mkAddress RCX (-16)) w)).

Lemma extended_checked rt h w em ac u v side need :
  bytes u = bytes w -> mapped u = mapped w ->
  extended_ready em ac u v ->
  get_reg S64 RAX u = get_reg S64 RAX w ->
  native_policy w side 10 need 8 ->
  extended_attempt rt h w em ac u v side need.
Proof.
  intros B M Ready A Policy.
  pose proof (extended_register _ _ _ _ Ready RAX ltac:(discriminate)) as P.
  split; [exact B|]. split; [exact M|]. split; [exact Ready|].
  split; [congruence|]. split; [exact Policy|]. split; [apply extended_step|].
  intros -> i Range. rewrite P, A. exact (full_operand_bounds _ _ _ _ Policy i Range).
Qed.

Definition extended_pc first em ac :=
  (first + List.length (local_extended_setup em ac))%nat.

Definition tested_extended rt hs entry code s first em ac side x need :=
  extended_payload ac x need ->
  nth_error code (extended_pc first em ac) = Some (local_extended_line need) /\
  forall n v, arrives rt hs entry code s n (extended_pc first em ac) v ->
    exists k u, n = (k + List.length (local_extended_setup em ac))%nat /\
      arrives rt hs entry code s k first u /\
      extended_attempt rt (hs n (extended_pc first em ac)) u em ac u v side need.

Theorem extended_paired rt hs entry code s first em b i ac side x need :
  placed_at code first (reuse_body em b i ac) ->
  tested_entry rt hs entry code s first side x need ->
  tested_extended rt hs entry code s first em ac side x need.
Proof.
  intros Body Entry Extended.
  pose proof (extended_body _ _ _ _ _ _ _ _ Extended Body) as Here.
  split; [exact (proj2 (proj2 Here))|]. intros n v Seen.
  destruct (extended_arrival _ _ _ _ _ _ _ _ _ _ _ _ Extended Here Seen)
    as (k & u & Count & At & Ready).
  exists k,u. split; [exact Count|]. split; [exact At|].
  apply extended_checked; try reflexivity; [exact Ready|].
  specialize (Entry k u At). unfold operand_tests in Entry.
  rewrite (proj1 Here) in Entry. exact Entry.
Qed.

Theorem extended_reused rt hs entry code s start em ac p x need raw q n v :
  let delta := Fuse.access_offset ac in
  let setup := List.length (reuse_setup em p delta) in
  let first := (start + setup)%nat in
  let pc := extended_pc first em ac in
  extended_payload ac x need ->
  extended_reuse_at code start em ac p x need raw q ->
  arrives rt hs entry code s n pc v ->
  nth_error code pc = Some (local_extended_line need) /\
  exists j t a k u, k = (j + setup)%nat /\ arrives rt hs entry code s j start t /\
    reuse_word rt em p t = Some a /\
    n = (k + List.length (local_extended_setup em ac))%nat /\
    arrives rt hs entry code s k first u /\
    extended_ready em ac u v /\ get_reg S64 RAX v = raw_address a delta /\
    extended_transfer rt (hs n pc) v need (raw_address a delta) /\
    forall old, supporting_history rt hs entry code s j t a raw q old ->
      extended_attempt rt (hs n pc) (reloaded_pair old t (raw_address a delta))
        em ac u v None need.
Proof.
  intros delta setup first pc Extended (Here & Reuse) Seen.
  split; [exact (proj2 (proj2 Here))|].
  destruct (extended_arrival _ _ _ _ _ _ _ _ _ _ _ _ Extended Here Seen)
    as (k & u & Count & At & Ready).
  destruct (Reuse rt hs entry s k u At) as (j & t & a & Time & Prior & Word & P & B & M & Policy).
  exists j,t,a,k,u. split; [exact Time|]. split; [exact Prior|]. split; [exact Word|].
  split; [exact Count|]. split; [exact At|]. split; [exact Ready|].
  assert (Address : get_reg S64 RAX v = raw_address a delta).
  { rewrite (extended_register _ _ _ _ Ready RAX ltac:(discriminate)). exact P. }
  split; [exact Address|]. split; [rewrite <- Address; apply extended_step|].
  intros old Support. apply extended_checked; [exact B|exact M|exact Ready| |exact (Policy old Support)].
  rewrite reloaded_address. unfold delta. rewrite <- P. symmetry. apply wrap_small, get_reg_range.
Qed.
