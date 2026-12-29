(** A [[half_check|half check]] takes one bound from an
    earlier access. We recover that bound from the machine
    state on the earlier visit. The two addresses must differ
    by the offset that the validator used. We allow subtraction
    to wrap and the object to have been freed in between.

    The proof separates what the comparisons establish from
    what the runtime must preserve. A live object keeps its
    upper bound. An object that has been freed can lose its
    entire extent, but its header records the free. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Syntax Values Memory Validate Renew.
From Backend Require Import Asm Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Checks Amd64Guarded Amd64ReusedCheck
  Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt
  Amd64NativePolicy Amd64NativeHeader.
Local Open Scope Z_scope.

(** ## The address of a later access

    Nanofil computes an address modulo the word size. The
    validator puts a tighter bound on the signed displacement.
    That leaves enough room to interpret the result of the
    signed comparison in a lower half check. *)

Definition upper_word s :=
  read_at S64 (bytes s) (effective_address (mkAddress RCX (-16)) s).

Definition signed_distance d := (d + 2 ^ 63) mod 2 ^ 64 - 2 ^ 63.

Lemma word_distance old s d :
  get_reg S64 RAX s = wrap S64 (get_reg S64 RAX old + d) ->
  get_reg S64 RAX s = wrap S64 (get_reg S64 RAX old + signed_distance d).
Proof.
  intro Shift.
  assert (Mod : get_reg S64 RAX s mod 2 ^ 64 =
      (get_reg S64 RAX old + d) mod 2 ^ 64).
  { rewrite Z.mod_small by apply get_reg_range. exact Shift. }
  pose proof (half_address _ _ _ 0 0 Mod) as Eq.
  unfold raw_address in Eq. repeat rewrite Z.add_0_r in Eq.
  rewrite Z.sub_0_r, Z.mod_small, Z.add_mod_idemp_l in Eq
    by first [apply get_reg_range|lia].
  exact Eq.
Qed.

Lemma signed_word x :
  - 2 ^ 63 <= x < 2 ^ 63 -> signed_at S64 (wrap S64 x) = x.
Proof.
  intro Range. apply signed_at_of_fits.
  now rewrite fits_signed_iff.
Qed.

(** ## The omitted comparison

    An upper check reads the current end of the object.
    A lower check tests the free bit instead. Only the
    second case needs an invariant about the end field on
    a live object. Neither case borrows write permission. *)

Definition live_end old s :=
  native_flags s 4 ->
    accessible S64 (effective_address (mkAddress RCX (-16)) s) s = true /\
    upper_word old <= upper_word s.

Definition follows_span old s side span n d :=
  get_reg S64 RCX s = get_reg S64 RCX old /\
  get_reg S64 RAX s = wrap S64 (get_reg S64 RAX old + d) /\
  get_reg S64 RAX old <= 2 ^ 48 /\
  half_known side 0 n d 0 span = true /\
  (side = Lower -> live_end old s).

Lemma half_distance side n d span :
  half_known side 0 n d 0 span = true ->
  -2 ^ 62 <= signed_distance d <= 2 ^ 62 /\
    match side with
    | Upper => 0 <= signed_distance d
    | Lower => signed_distance d + n <= span
    end.
Proof.
  unfold half_known, near_offset, signed_distance. cbv zeta.
  destruct side; rewrite !andb_true_iff, !Z.leb_le; lia.
Qed.

Theorem completed_half old s side span r al n need align d :
  0 < span ->
  native_policy old None span r al ->
  follows_span old s side span n d ->
  native_policy s (Some side) n need align ->
  native_policy s None n need align.
Proof.
  intros Positive [_ [[NotNull Minimum] [_ [End _]]]]
    [Base [Shift [Limit [Known Live]]]] [Aligned Tests].
  assert (Modulus : size_modulus S64 = 2 ^ 64) by reflexivity.
  fold (upper_word old) in End.
  pose proof (get_reg_range S64 RCX old) as Word.
  pose proof (word_distance _ _ _ Shift) as Address.
  destruct (half_distance _ _ _ _ Known) as [Near Direction].
  split; [exact Aligned|].
  destruct side.
  - split; [|exact (proj1 Tests)]. unfold native_base.
    rewrite Base, Address, wrap_small by lia. lia.
  - destruct Tests as [Signed Flags].
    assert (Low : signed_at S64 (get_reg S64 RCX s) = get_reg S64 RCX old).
    { rewrite Base. rewrite <- (wrap_small S64 (get_reg S64 RCX old) Word) at 1.
      apply signed_word. lia. }
    rewrite Low, Address, signed_word in Signed by lia.
    rewrite wrap_small in Address by lia.
    assert (NotFreed : native_flags s 4).
    { destruct need; [exact Flags|now apply Amd64NativePolicy.flags_for_read]. }
    destruct (Live eq_refl NotFreed) as [Mapped Persist].
    split.
    + unfold native_base. rewrite Base. lia.
    + split; [exact Mapped|]. split.
      * fold (upper_word s). lia.
      * intro WriteBit. now rewrite WriteBit in Flags.
Qed.

(** ## Chains of checks

    Each link records where the processor reached an access,
    and how its address and header relate to the previous
    visit. The chain can cross branches and loop iterations.
    We recover the tests from the code at each position. *)

Inductive guarded_history rt hs entry code s :
    nat -> machine -> Z -> rights -> Z -> Prop :=
| InitialGuard pc cx tick v n r al :
    supported_check n al ->
    placed_at code pc (guard_lines cx None n r al) ->
    arrives rt hs entry code s tick
      (pc + List.length (guard_lines cx None n r al))%nat v ->
    guarded_history rt hs entry code s tick v n r al
| SubsequentGuard pc cx tick v n r al earlier old span prior align side d :
    supported_check n al ->
    placed_at code pc (guard_lines cx (Some side) n r al) ->
    arrives rt hs entry code s tick
      (pc + List.length (guard_lines cx (Some side) n r al))%nat v ->
    (earlier < tick)%nat ->
    follows_span old v side span n d ->
    guarded_history rt hs entry code s earlier old span prior align ->
    guarded_history rt hs entry code s tick v n r al.

Theorem history_policy rt hs entry code s tick v n r al :
  guarded_history rt hs entry code s tick v n r al ->
  supported_check n al /\ native_policy v None n r al.
Proof.
  intro History.
  induction History as [pc cx tick v n r al Size Lines Here
    |pc cx tick v n r al earlier old span prior align side d Size Lines Here
      Before Shift History [[Wide _] Policy]].
  - split; [exact Size|]. exact (arrival_native _ _ _ _ _ _ _ _ _ _ _ _ _ Size Lines Here).
  - split; [exact Size|].
    apply (completed_half _ _ _ _ _ _ _ _ _ _ (proj1 Wide) Policy Shift).
    exact (arrival_native _ _ _ _ _ _ _ _ _ _ _ _ _ Size Lines Here).
Qed.
