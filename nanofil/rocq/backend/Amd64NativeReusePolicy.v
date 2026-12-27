(** A [[raw-access|raw access]] can reuse an earlier check of a
    wider span. We show that testing just the requested operand
    would succeed in the current memory. The earlier guard must
    have checked the same address calculation, and the header
    must still describe the same object with the same rights.

    The machine need not reload the lower bound. We restore
    both input words in a copy of the current state to specify
    the test the compiler omitted. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Syntax Values Memory Validate Coverage.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Checks Amd64Guarded Amd64ReusedCheck Amd64NativePolicy
  Amd64NativeHeader Amd64NativeOperand Amd64NativeRenew.
Local Open Scope Z_scope.

(** ## Restoring the two words

    We first restore the inputs of the earlier guard. Restoring
    the address of a smaller operand changes neither the header
    bytes nor the lower bound. *)

Definition reloaded_pair old s a :=
  set_reg S64 RAX a (set_reg S64 RCX (get_reg S64 RCX old) s).

Lemma reloaded_address old s a :
  get_reg S64 RAX (reloaded_pair old s a) = wrap S64 a.
Proof. unfold reloaded_pair. now apply get_set_reg_same. Qed.

Lemma reloaded_lower old s a :
  get_reg S64 RCX (reloaded_pair old s a) = get_reg S64 RCX old.
Proof.
  unfold reloaded_pair. rewrite get_set_reg_other by discriminate.
  rewrite get_set_reg_same by reflexivity. apply wrap_small, get_reg_range.
Qed.

Lemma restored_guard old s lo hi r al :
  native_policy old None (hi-lo) r al ->
  16 <= get_reg S64 RCX old -> header_preserved old s ->
  native_policy (reloaded_pair old s (get_reg S64 RAX old)) None (hi-lo) r al.
Proof.
  intros Pass Base Keep. eapply reload_policy; [exact Base|exact Keep| | |exact Pass].
  - rewrite reloaded_address. apply wrap_small, get_reg_range.
  - apply reloaded_lower.
Qed.

(** ## Moving inside the range

    The validator compares both endpoints and checks alignment
    of the displacement. The original upper bound is a machine
    word, so the new address cannot wrap past the end of the
    address space. *)

Lemma covered_offset raw q x off need lo hi r al :
  Validate.raw_access raw = Some (q,x,off,need) ->
  covered_access raw q lo hi r al = true ->
  let size := access_size_align x in
  lo <= off /\ off + fst size <= hi /\
  al mod snd size = 0 /\ (off - lo) mod snd size = 0 /\
  rights_allow r need = true.
Proof.
  intros Raw Covered. unfold covered_access in Covered. rewrite Raw in Covered.
  destruct (access_size_align x) as [n align].
  rewrite !andb_true_iff, !Z.leb_le, !Z.eqb_eq in Covered. cbn. tauto.
Qed.

Lemma shift_policy old s lo hi off a r al need n align :
  native_policy (reloaded_pair old s (get_reg S64 RAX old)) None (hi-lo) r al ->
  get_reg S64 RAX old = raw_address a lo ->
  0 < n -> 0 < align -> lo <= off -> off + n <= hi ->
  al mod align = 0 -> (off-lo) mod align = 0 -> rights_allow r need = true ->
  native_policy (reloaded_pair old s (raw_address a off)) None n need align.
Proof.
  intros Original Address Width Positive Start End Div Delta Allow.
  unfold native_policy, native_base, native_upper, native_flags, accessible in *.
  cbn zeta in Original |- *.
  unfold effective_address in Original |- *.
  cbn [address_base address_displacement] in Original |- *.
  rewrite !reloaded_address, !reloaded_lower in Original |- *.
  rewrite wrap_small in Original by apply get_reg_range.
  destruct Original as [Aligned [[Nonzero Low] [Mapped [High Flags]]]].
  pose proof (read_at_range S64
    (bytes (reloaded_pair old s (get_reg S64 RAX old)))
    (wrap S64 (get_reg S64 RCX old + -16))) as Limit.
  assert (Modulus : size_modulus S64 = 2 ^ 64) by reflexivity.
  assert (Shift : raw_address a off = get_reg S64 RAX old + (off - lo)).
  { rewrite Address. apply raw_address_within; lia. }
  pose proof (get_reg_range S64 RAX old) as Word.
  rewrite Shift, wrap_small by lia. split.
  - apply aligned_add; [exact Positive| |exact Delta].
    exact (aligned_divisor _ _ _ Positive Aligned Div).
  - split; [split; lia|]. split; [exact Mapped|]. split.
    + cbn [reloaded_pair bytes set_reg] in High |- *. lia.
    + destruct r,need; try discriminate; exact Flags.
Qed.

Theorem covered_policy old s raw q x off need lo hi r al a :
  Validate.raw_access raw = Some (q,x,off,need) ->
  covered_access raw q lo hi r al = true ->
  native_policy old None (hi-lo) r al ->
  16 <= get_reg S64 RCX old ->
  get_reg S64 RAX old = raw_address a lo ->
  header_preserved old s ->
  operand_tests (reloaded_pair old s (raw_address a off)) None x need.
Proof.
  intros Raw Use Pass Base Address Keep.
  destruct (covered_offset _ _ _ _ _ _ _ _ _ Raw Use) as (Low & High & Div & Delta & Allow).
  destruct (access_size_align_pos x) as [Width Align].
  exact (shift_policy _ _ _ _ _ _ _ _ _ _ _
    (restored_guard _ _ _ _ _ _ Pass Base Keep)
    Address Width Align Low High Div Delta Allow).
Qed.
