(** The [[check]] and the integer memory instruction can be
    several lines apart. A store can first load a value from
    the stack. A [[cas|compare-and-exchange]] also overwrites
    both registers that held the address and the lower bound.

    The intervening moves leave memory alone. We follow the
    address through them and show that the instruction can
    change only bytes inside the checked operand. A read
    cannot change even those bytes. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Guarded Amd64ReusedCheck
  Amd64Procedure Amd64RawLoad Amd64LoopGuard Amd64LoopOperand Amd64LoopOperandStep
  Amd64LoopAttempt Amd64LoopAttemptOperand Amd64LoopAccess Amd64NativePolicy
  Amd64NativeHeader Amd64NativeOperand Amd64NativeCompilation.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The effect on memory

    We compare the state after the instruction with the one
    just after the guard. On a failed comparison the locked
    instruction can return a new accumulator value while it
    leaves the byte map unchanged. *)

Definition transfer_effect w t z p need :=
  mapped t = mapped w /\
  (bytes t = bytes w \/
    need = Write /\ exists value, bytes t = write_at z (bytes w) p value).

Lemma transfer_outside w t z p need :
  transfer_effect w t z p need ->
  forall a, a < p \/ p + Z.of_nat (size_bytes z) <= a -> bytes t a = bytes w a.
Proof.
  intros [_ [Same|[_ [value Written]]]] a Apart.
  - now rewrite Same.
  - rewrite Written. now apply write_bytes_outside.
Qed.

Lemma transfer_header w t z p need :
  transfer_effect w t z p need ->
  16 <= get_reg S64 RCX w -> get_reg S64 RCX w <= p ->
  header_preserved w t.
Proof.
  intros Effect Base Start. apply header_below; [exact Base|exact (proj1 Effect)|].
  intros a Range. apply (transfer_outside _ _ _ _ _ Effect). left. lia.
Qed.

(** The address of the header field wraps if a corrupt lower
    bound is too small. When the base is at least sixteen, the
    whole header fits at the addresses just below the base. *)
Definition full_transfer rt h l w v z addr need al :=
  let p := effective_address addr v in
  let width := Z.of_nat (size_bytes z) in
  decoded_payload l = Some (z,addr) /\
  p = get_reg S64 RAX w /\ bytes v = bytes w /\ mapped v = mapped w /\
  native_policy w None width need al /\
  (forall off, 0 <= off < width ->
     wrap S64 (p + off) = p + off /\
     get_reg S64 RCX w <= p + off <
       read_at S64 (bytes v) (effective_address (mkAddress RCX (-16)) w)) /\
  (accessible z p v = false -> procedure_step rt h l v = None) /\
  forall action t, procedure_step rt h l v = Some (action,t) ->
    accessible z p v = true /\ action = Continue None /\
    transfer_effect w t z p need /\
    (forall a, a < p \/ p + width <= a -> bytes t a = bytes w a) /\
    (16 <= get_reg S64 RCX w -> header_preserved w t).

(** In a read the basic decoder sees an ordinary or extending
    move into a register. Immediate stores and locked exchanges
    use the extended decoder, so they count as possible writes. *)
Definition read_line l :=
  match decode_line l with Some i => stores i = false | None => False end.

Lemma full_transfer_decoded rt h l w v z addr need al :
  decoded_payload l = Some (z,addr) ->
  (need = Read -> read_line l) ->
  effective_address addr v = get_reg S64 RAX w ->
  bytes v = bytes w -> mapped v = mapped w ->
  native_policy w None (Z.of_nat (size_bytes z)) need al ->
  full_transfer rt h l w v z addr need al.
Proof.
  intros Decoded Mode Address Bytes Mapping Tests.
  unfold full_transfer. set (p := effective_address addr v).
  split; [exact Decoded|]. split; [exact Address|]. split; [exact Bytes|].
  split; [exact Mapping|]. split; [exact Tests|].
  split.
  { intros off Index. unfold p. rewrite Address, Bytes.
    exact (full_operand_bounds _ _ _ _ Tests off Index). }
  split.
  { intro Unmapped. destruct (procedure_step rt h l v) as [[act t]|] eqn:Step;
      [|reflexivity].
    pose proof (decoded_payload_accessible _ _ _ _ _ _ _ _ Step Decoded) as Mapped.
    unfold p in Unmapped. congruence. }
  intros action t Step.
  destruct (decoded_payload_frame _ _ _ _ _ _ _ _ Step Decoded)
    as (Mapped & Action & Map & Changes).
  split; [exact Mapped|]. split; [exact Action|].
  assert (Effect : transfer_effect w t z p need).
  { split; [congruence|]. destruct Changes as [Same|[WriteLine [value Store]]].
    - left. congruence.
    - right. split.
      + destruct need; [|reflexivity]. specialize (Mode eq_refl).
        unfold read_line in Mode. destruct (decode_line l); [congruence|contradiction].
      + exists value. now rewrite Store, Bytes. }
  split; [exact Effect|]. split; [exact (transfer_outside _ _ _ _ _ Effect)|].
  intro Base. apply (transfer_header _ _ _ _ _ Effect Base).
  unfold p. rewrite Address. exact (proj2 (proj1 (proj2 Tests))).
Qed.

(** ## Reaching the operand

    We recover the state just after the guard on this visit,
    even if a loop has run the same code many times. The
    count of intervening moves selects the right visit. *)

Local Open Scope nat_scope.

Definition reads_operand body offset :=
  exists l, nth_error body offset = Some l /\ read_line l.

Definition full_attempts rt hs entry code s first offset ac x need :=
  let pos := first + offset in
  let addr := mkAddress (payload_register ac) 0 in
  forall z n v,
    integer_payload ac = Some z ->
    arrives rt hs entry code s n pos v ->
    offset <= n /\ exists w l,
      arrives rt hs entry code s (n-offset) first w /\
      nth_error code pos = Some l /\
      full_transfer rt (hs n pos) l w v z addr need (snd (Validate.access_size_align x)).

Lemma full_route_transfer rt hs entry code s first x need body offset ac :
  (forall z, integer_payload ac = Some z ->
    payload_route_memory z offset (payload_register ac) body) ->
  (forall z, integer_payload ac = Some z -> integer_kind ac = Some (x,need)) ->
  (forall z, integer_payload ac = Some z -> need = Read -> reads_operand body offset) ->
  placed_at code first body ->
  tested_entry rt hs entry code s first None x need ->
  full_attempts rt hs entry code s first offset ac x need.
Proof.
  intros Layout Kind ReadOnly Body Entry z n v Width Seen.
  destruct (arrival_route_memory _ _ _ _ _ _ _ _ _ _ _ _ (Layout z Width) Body Seen)
    as (Count & (op & suffix & args & Line & Decoded) & w & Start & Address & Bytes & Map).
  split; [exact Count|]. exists w,(Ins op suffix args).
  split; [exact Start|]. split; [exact Line|].
  apply full_transfer_decoded;
    [exact Decoded| |exact Address|exact Bytes|exact Map|].
  - intro Reading. destruct (ReadOnly _ Width Reading) as (l & At & Read).
    pose proof (Body _ _ At) as Same. rewrite Line in Same. now injection Same as <-.
  - rewrite <- (payload_width _ _ _ _ (Kind _ Width) Width). exact (Entry _ _ Start).
Qed.

(** A load can target an allocated register or a scratch
    register for a spilled destination. In either case its
    first instruction decodes as a read of the operand. *)
Lemma allocated_read_operand rc b index ac x z :
  integer_kind ac = Some (x,Read) -> integer_payload ac = Some z ->
  reads_operand (rraw_access rc b index ac) (payload_offset rc ac).
Proof.
  destruct ac as [d k t off p| | | | |]; try discriminate.
  intros _ Width. unfold reads_operand. cbn [rraw_access payload_offset]. unfold rraw_load.
  destruct t as [| | | |[]], k; cbn [integer_payload integer_load] in Width;
    try discriminate; destruct (nm_find d (rc_reg rc)) as [[]|];
    eexists; split; reflexivity.
Qed.

Theorem full_attempt_safe rt hs entry code s first x need rc b index ac raw q v :
  Fuse.proven_access Fuse.Heap raw q (AtValue v) = Some ac ->
  Validate.raw_access raw = Some (q,x,0%Z,need) ->
  placed_at code first (rraw_access rc b index ac) ->
  tested_entry rt hs entry code s first None x need ->
  full_attempts rt hs entry code s first (payload_offset rc ac) ac x need.
Proof.
  intros Selected Raw Body Entry.
  eapply full_route_transfer; [apply payload_layout_memory| | |exact Body|exact Entry].
  - intros z Width. exact (selected_kind _ _ _ _ _ _ _ _ Selected Raw Width).
  - intros z Width Reading. subst need.
    exact (allocated_read_operand _ _ _ _ _ _ (selected_kind _ _ _ _ _ _ _ _ Selected Raw Width) Width).
Qed.
