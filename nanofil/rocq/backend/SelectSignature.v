(** A fast call compares the signature in the function object with a
    machine word. Equal signatures identify the kinds of the argument
    and return words, but they do not distinguish W from L. *)

From Stdlib Require Import List ZArith Lia Bool.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Plan Abi Amd64Word.
Import ListNotations.
Local Open Scope Z_scope.

Definition scalar k := k = W \/ k = L \/ k = P.
Definition digit k := match k with P => 7 | _ => 0 end.
Definition number ks := bijective_value (map digit ks).

Lemma digits ks : Forall scalar ks -> all_some class_digit ks = Some (map digit ks).
Proof.
  induction 1 as [|k ks K _ IH]; [reflexivity|]. cbn [all_some map]. rewrite IH.
  destruct K as [->|[->| ->]]; reflexivity.
Qed.

Lemma number_pos ks : 0 <= number ks.
Proof.
  unfold number. induction ks as [|k ks IH]; [reflexivity|]. cbn [map bijective_value]. destruct k; cbn [digit]; lia.
Qed.

Lemma number_words ks ts : Forall scalar ks -> Forall scalar ts -> number ks = number ts -> same_words ks ts = true.
Proof.
  intro H. revert ts. induction H as [|k ks K _ IH]; intros ts T Eq; destruct T as [|t ts T Rest].
  - reflexivity.
  - change (0 = digit t + 1 + 11 * number ts) in Eq. pose proof (number_pos ts). destruct t; cbn [digit] in Eq; lia.
  - change (digit k + 1 + 11 * number ks = 0) in Eq. pose proof (number_pos ks). destruct k; cbn [digit] in Eq; lia.
  - change (digit k + 1 + 11 * number ks = digit t + 1 + 11 * number ts) in Eq.
    assert (D : digit k = digit t /\ number ks = number ts) by (destruct k,t; cbn [digit] in *; lia).
    specialize (IH _ Rest (proj2 D)). unfold same_words in *. cbn [map_option].
    destruct (map_option word_class ks), (map_option word_class ts); try discriminate.
    destruct K as [->|[->| ->]], T as [->|[->| ->]]; try discriminate (proj1 D); exact IH.
Qed.

Lemma components r ks s : Forall scalar (return_words r) -> (List.length (return_words r) <= 1)%nat ->
  Forall scalar ks -> signature r ks = Some s -> 0 < s < never_signature ->
  0 <= number (return_words r) < 133 /\ s = 1 + number (return_words r) + 133 * number ks.
Proof.
  intros R Len K. unfold signature,word_codes.
  assert (Ret : ret_kinds r = Some (return_words r)).
  { destruct r as [k| | |]; try reflexivity. inversion R as [|? ? C _]; subst. destruct C as [->|[->| ->]]; reflexivity. }
  rewrite Ret. cbn. rewrite (digits _ R),(digits _ K). cbn zeta.
  destruct (Zlength ks <=? 16); intro Eq; injection Eq as <-; intro Range; [|lia]. split; [|reflexivity].
  destruct (return_words r) as [|k [|k' tl]]; [change (0 <= 0 < 133); lia| |cbn in Len; lia].
  destruct k; cbn [number digit map bijective_value]; lia.
Qed.

Theorem signature_words r ks s r' ks' s' :
  Forall scalar (return_words r) -> (List.length (return_words r) <= 1)%nat -> Forall scalar ks ->
  Forall scalar (return_words r') -> (List.length (return_words r') <= 1)%nat -> Forall scalar ks' ->
  signature r ks = Some s -> signature r' ks' = Some s' ->
  0 < s < never_signature -> 0 < s' < never_signature -> wrap S64 s = wrap S64 s' ->
  same_words ks ks' = true /\ same_words (return_words r) (return_words r') = true.
Proof.
  intros R L K R' L' K' S S' Range Range' Eq.
  pose proof (components _ _ _ R L K S Range). pose proof (components _ _ _ R' L' K' S' Range').
  unfold wrap in Eq. change (size_modulus S64) with 18446744073709551616 in Eq.
  unfold never_signature in *. rewrite !Z.mod_small in Eq by lia. split; apply number_words; auto; lia.
Qed.
