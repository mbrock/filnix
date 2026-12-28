(** A [[poll]] discards incoming permissions in the
    IR validator. Every trip has to establish a new
    permission before copying any words. We extract
    the exact bounds needed by each emitted load and
    store from the validator's answer. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Nanofil Require Import IRNotation.
From Backend Require Import Amd64Patch Amd64WordMoves Amd64CopyLoop.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma moves_before st n ms rest fuel :
  (List.length ms <= fuel)%nat ->
  checked_insts st fuel (map word_move ms ++ rest) [authority n] =
    if forallb (move_test n) ms
    then checked_insts st (fuel - List.length ms) rest [authority n]
    else None.
Proof.
  revert fuel. induction ms as [|m ms IH]; intros fuel Enough.
  - cbn [map app List.length forallb]. now rewrite Nat.sub_0_r.
  - destruct fuel as [|fuel]; [inversion Enough|].
    cbn [map app checked_insts forallb List.length Nat.sub]. rewrite move_rest.
    destruct (move_test n m); [apply IH; now apply le_S_n|reflexivity].
Qed.

Lemma moves_and_count st n s d ms :
  let body := move_insts n s d ms ++ copy_count in
  checked_insts st (S (List.length body)) body [] =
    if forallb (move_test n) (moves s d ms) then Some [authority n] else None.
Proof.
  intro body. unfold body,move_insts. set (xs := moves s d ms).
  cbn [app List.length checked_insts].
  change (checked_insts st (S (S (List.length (map word_move xs ++ copy_count))))
    (map word_move xs ++ copy_count) [authority n] =
    if forallb (move_test n) xs then Some [authority n] else None).
  rewrite moves_before by (rewrite length_app, length_map; lia).
  replace (S (S (List.length (map word_move xs ++ copy_count))) - List.length xs)%nat
    with 4%nat by (rewrite length_app,length_map; cbn [copy_count List.length]; lia).
  now destruct (forallb _ _).
Qed.

Lemma copy_pass st n s d ms :
  evidence_pass st (copy_loop n s d ms) = forallb (move_test n) (moves s d ms).
Proof.
  unfold evidence_pass. cbn [copy_loop copy_trip fn_blocks fold_left b_insts].
  change (checked_insts _ _ [] _) with (Some (@nil fact)) at 1.
  cbn beta iota zeta.
  match goal with
  | |- context [checked_insts _ _ (move_insts _ _ _ _ ++ copy_count) ?start] =>
    change start with (@nil fact)
  end.
  rewrite moves_and_count. now destruct (forallb _ _).
Qed.

Theorem copy_bounded n s d ms :
  valid (loop_module n s d ms) = Some true ->
  8 <= n /\ Forall (fits_move n) (moves s d ms).
Proof.
  intro Valid.
  destruct (validated_evidence _ (copy_loop n s d ms) Valid eq_refl (or_introl eq_refl))
    as (st & Pass).
  rewrite copy_pass, move_tests in Pass. split; [|exact Pass].
  apply Forall_inv in Pass. unfold fits_move in Pass. cbn [displacement] in Pass. lia.
Qed.
