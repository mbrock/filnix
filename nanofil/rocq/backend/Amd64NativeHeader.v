(** A full [[check]] compares the address in [%rax] with the
    [[lower]] bound in [%rcx] and the upper bound in memory.
    It puts every byte of the operand inside those bounds.
    If the header fits below the base, a store to the operand
    also leaves the header intact.

    These facts concern the bounds the machine actually read.
    An application to a particular object must still identify
    its base and show that its header describes that object. *)

From Stdlib Require Import ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Checks Amd64Flow Amd64NativePolicy.
Local Open Scope Z_scope.

(** ## Each byte of an operand

    The upper bound comes from an unsigned word in memory.
    Even when that word has every bit set, the last byte
    must have an address strictly below it. *)

Theorem full_operand_bounds s n r al :
  native_policy s None n r al ->
  forall off, 0 <= off < n ->
    let a := get_reg S64 RAX s + off in
    wrap S64 a = a /\
    get_reg S64 RCX s <= a <
      read_at S64 (bytes s) (effective_address (mkAddress RCX (-16)) s).
Proof.
  intros [_ [[_ Lower] [_ [Upper _]]]] off Span a.
  pose proof (get_reg_range S64 RAX s).
  pose proof (read_at_range S64 (bytes s) (effective_address (mkAddress RCX (-16)) s)).
  unfold a. split; [apply wrap_small|]; lia.
Qed.

Theorem full_operands_inside s n r al :
  native_policy s None n r al ->
  forall off, 0 <= off < n ->
    get_reg S64 RCX s <= wrap S64 (get_reg S64 RAX s + off) <
      read_at S64 (bytes s) (effective_address (mkAddress RCX (-16)) s).
Proof.
  intros Policy off Span.
  destruct (full_operand_bounds _ _ _ _ Policy off Span) as [Eq Bounds].
  now rewrite Eq.
Qed.

(** ## Reading the same header again

    A later access can reload the same pair of words into the
    two registers. The checks depend only on that pair, the
    mapping and the contents of the header. *)

Definition header_preserved s t :=
  mapped t = mapped s /\
  forall d, -16 <= d < 0 ->
    let a := effective_address (mkAddress RCX d) s in
    bytes t a = bytes s a.

Lemma header_below s t :
  16 <= get_reg S64 RCX s ->
  mapped t = mapped s ->
  (forall a, get_reg S64 RCX s - 16 <= a < get_reg S64 RCX s -> bytes t a = bytes s a) ->
  header_preserved s t.
Proof.
  intros Base Map Keep. split; [exact Map|].
  intros d Range a. apply Keep. unfold a, effective_address.
  cbn [address_base address_displacement]. pose proof (get_reg_range S64 RCX s).
  rewrite wrap_small by lia. lia.
Qed.

Lemma header_read s t z d :
  16 <= get_reg S64 RCX s ->
  header_preserved s t ->
  -16 <= d -> d + Z.of_nat (size_bytes z) <= 0 ->
  let p := effective_address (mkAddress RCX d) s in
  read_at z (bytes t) p = read_at z (bytes s) p.
Proof.
  intros Base [_ Keep] Start End p. apply read_at_agree.
  intros i Index. specialize (Keep (d+i) ltac:(lia)).
  cbn zeta in Keep. unfold p, effective_address in Keep |- *.
  cbn [address_base address_displacement] in Keep |- *.
  pose proof (get_reg_range S64 RCX s).
  rewrite wrap_small in Keep by lia. rewrite wrap_small by lia.
  now rewrite Z.add_assoc in Keep.
Qed.

Theorem reload_policy s t side n r al :
  16 <= get_reg S64 RCX s ->
  header_preserved s t ->
  get_reg S64 RAX t = get_reg S64 RAX s ->
  get_reg S64 RCX t = get_reg S64 RCX s ->
  native_policy s side n r al -> native_policy t side n r al.
Proof.
  intros Base Keep Address Lower Policy.
  pose proof (header_read _ _ S64 (-16) Base Keep ltac:(lia) ltac:(cbn; lia)) as Upper.
  pose proof (header_read _ _ S8 (-2) Base Keep ltac:(lia) ltac:(cbn; lia)) as Flags.
  unfold native_policy, native_upper, native_lower, native_base, native_flags, accessible.
  cbn zeta. unfold effective_address in Upper, Flags |- *.
  cbn [address_base address_displacement] in Upper, Flags |- *.
  now rewrite Address, Lower, (proj1 Keep), Upper, Flags.
Qed.

(** An ordinary register store leaves both address registers
    in place, so the same full check still passes afterward. *)
Theorem guarded_store_keeps_header h s t z src al :
  16 <= get_reg S64 RCX s ->
  native_policy s None (Z.of_nat (size_bytes z)) Write al ->
  step h (IStore z src (mkAddress RAX 0)) s = Next t ->
  header_preserved s t /\ native_policy t None (Z.of_nat (size_bytes z)) Write al.
Proof.
  intros Base Policy. cbn [step].
  destruct (accessible z (effective_address (mkAddress RAX 0) s) s); [|discriminate].
  intros Store. injection Store as <-.
  assert (Start : get_reg S64 RCX s <= effective_address (mkAddress RAX 0) s).
  { refine (proj1 (full_operands_inside _ _ _ _ Policy 0 _)).
    destruct z; cbn; lia. }
  assert (Keep : forall value,
    header_preserved s (set_bytes (write_at z (bytes s)
      (effective_address (mkAddress RAX 0) s) value) s)).
  { intro value. apply header_below; [exact Base|reflexivity|]. intros a Range.
    rewrite bytes_set_bytes. apply write_bytes_outside. left. lia. }
  split; [apply Keep|]. eapply reload_policy; [exact Base|apply Keep| | |exact Policy]; reflexivity.
Qed.
