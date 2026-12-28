(** We prove that a jump cannot confuse a block
    label with a local continuation in another
    block. The inliner can put single dots in names.
    The emitter reserves a double dot for the local
    suffix. We recover the boundary from the emitted
    string. *)

From Stdlib Require Import List String Ascii Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Text Plan Layout Regs Amd64Flow Amd64BlockNames Amd64EmitJumpRoute Amd64EmitSymbols.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** ## Reading the block component

    We stop at the first double dot. The parser
    returns both the component and the remaining
    suffix. This also distinguishes a whole block
    label from any local label. *)

Definition starts_dot s :=
  match s with EmptyString => false | String c _ => Ascii.eqb c "."%char end.

Fixpoint split_component s :=
  match s with
  | EmptyString => ("","")
  | String c tail =>
      if Ascii.eqb c "."%char && starts_dot tail then ("",s)
      else let '(stem,rest) := split_component tail in (String c stem,rest)
  end.

Definition reads_component s :=
  split_component s = (s,"") /\
  forall suffix, split_component (s ++ ".." ++ suffix) = (s,".." ++ suffix).

Lemma reads_empty : reads_component "".
Proof. split; reflexivity. Qed.

Lemma reads_letter c tail :
  c <> "."%char -> reads_component tail -> reads_component (String c tail).
Proof.
  intros Different [Whole Part]. apply Ascii.eqb_neq in Different.
  split.
  - cbn [split_component]. now rewrite Different, Whole.
  - intro suffix. specialize (Part suffix). cbn [String.append] in Part. cbn [String.append split_component]. now rewrite Different, Part.
Qed.

Lemma reads_dotted c tail :
  c <> "."%char -> reads_component tail -> reads_component (String "."%char (String c tail)).
Proof.
  intros Different [Whole Part]. apply Ascii.eqb_neq in Different.
  split.
  - cbn [split_component starts_dot]. now rewrite Different, Whole.
  - intro suffix. specialize (Part suffix). cbn [String.append] in Part. cbn [String.append split_component starts_dot]. now rewrite Different, Part.
Qed.

Lemma reads_plain tail : plain_tail tail = true -> reads_component tail.
Proof.
  revert tail. fix IH 1. intros [|c rest]; [intros; apply reads_empty|].
  cbn [plain_tail]. destruct (Ascii.eqb c "."%char) eqn:Dot.
  - apply Ascii.eqb_eq in Dot. subst c. destruct rest as [|h tail]; [discriminate|].
    rewrite andb_true_iff. intros [Letter Later]. apply reads_dotted; [|now apply IH].
    intro Eq. subst h. discriminate.
  - rewrite andb_true_iff. intros [_ Later]. apply reads_letter; [now apply Ascii.eqb_neq|now apply IH].
Qed.


Lemma reads_digit d s : reads_component s -> reads_component (digit d ++ s).
Proof.
  intro Tail. destruct d as [|[|[|[|[|[|[|[|[|[|[|d]]]]]]]]]]].
  all: apply reads_letter; [discriminate|exact Tail].
Qed.

Lemma reads_digits fuel n acc :
  reads_component acc -> reads_component (digits fuel n acc).
Proof.
  revert n acc. induction fuel as [|fuel IH]; intros n acc Read; [exact Read|].
  cbn [digits]. destruct (Z.div_eucl n ten) as [q r]. destruct (q =? 0).
  - now apply reads_digit.
  - now apply IH, reads_digit.
Qed.

Lemma reads_decimal z : reads_component (decimal z).
Proof.
  unfold decimal. destruct (z <? 0).
  - apply reads_letter; [discriminate|apply reads_digits, reads_empty].
  - apply reads_digits, reads_empty.
Qed.

Theorem reads_block cx b : reads_component (block_component cx b).
Proof.
  unfold block_component. destruct (plain_block b) as [s|] eqn:Plain.
  - destruct b as [|[|c tail]| |]; try discriminate.
    cbn [plain_block] in Plain.
    destruct (IrText.is_alnum (nat_of_ascii c)) eqn:Letter; [|discriminate].
    cbn [andb] in Plain. destruct (plain_tail tail) eqn:Rest; [|discriminate].
    injection Plain as <-. apply reads_letter; [intros ->; discriminate|now apply reads_plain].
  - destruct (nm_find _ _) as [[i _]|].
    + apply reads_letter; [discriminate|apply reads_decimal].
    + apply reads_letter; [discriminate|apply reads_plain; reflexivity].
Qed.


(** ## Separating the labels

    The numeric and plain spellings identify blocks
    uniquely in the emitter's table. The index of
    a local continuation identifies the arm that
    produced it. *)

Lemma cancel_label prefix s t :
  prefix ++ s = prefix ++ t -> s = t.
Proof.
  intro Same. apply String.eqb_eq in Same. rewrite label_prefix in Same. now apply String.eqb_eq.
Qed.

Lemma block_not_local cx b c index tag :
  block_label cx b <> local_label cx c index tag.
Proof.
  unfold block_label, local_label. intro Same.
  repeat apply cancel_label in Same.
  apply (f_equal split_component) in Same.
  rewrite (proj1 (reads_block cx b)), (proj2 (reads_block cx c)) in Same. discriminate.
Qed.

(** ## Reading the local index

    The emitter uses a decimal instruction number
    inside a block. It uses a short word instead
    for the final jump. The two sets of names are
    disjoint and neither uses a dot. *)

Definition local_index s := jump_index s \/ exists i, s = decimal i.

Lemma jump_not_decimal i : ~jump_index (decimal i).
Proof.
  pose proof (decimal_excludes "j"%char i eq_refl) as J.
  pose proof (decimal_excludes "t"%char i eq_refl) as T.
  pose proof (decimal_excludes "f"%char i eq_refl) as F.
  intros [Eq|[Eq|[Eq|Eq]]]; rewrite Eq in J, T, F; discriminate.
Qed.

Lemma index_excludes i : local_index i -> excludes "."%char i = true.
Proof.
  intros [[->|[->|[->| ->]]]|[n ->]]; try reflexivity.
  apply decimal_excludes. reflexivity.
Qed.

Theorem indexed_labels_identify cx bs b c i t j u :
  cx_blocks cx = block_table bs 0 nm_empty ->
  In b (map pb_label bs) -> In c (map pb_label bs) ->
  local_index i -> local_index j ->
  local_label cx b i t = local_label cx c j u ->
  b = c /\ i = j /\ t = u.
Proof.
  intros Table B C I J. unfold local_label. intro Same.
  repeat apply cancel_label in Same.
  apply (f_equal split_component) in Same.
  rewrite (proj2 (reads_block cx b)), (proj2 (reads_block cx c)) in Same.
  injection Same as Head Rest. split.
  - exact (block_component_injective _ _ _ _ Table B C Head).
  - exact (split_fields _ _ _ t u (index_excludes _ I) (index_excludes _ J) Rest).
Qed.

Theorem local_labels_identify cx bs b c i t j u :
  cx_blocks cx = block_table bs 0 nm_empty ->
  In b (map pb_label bs) -> In c (map pb_label bs) ->
  jump_index i -> jump_index j ->
  local_label cx b i t = local_label cx c j u ->
  b = c /\ i = j.
Proof.
  intros Table B C I J Same.
  destruct (indexed_labels_identify _ _ _ _ _ _ _ _ Table B C
    (or_introl I) (or_introl J) Same) as [-> [-> _]]. now split.
Qed.


Definition function_label cx suffix := ".L" ++ cx_name cx ++ ".." ++ suffix.

Lemma block_not_shared cx b s : block_label cx b <> function_label cx s.
Proof.
  unfold block_label, function_label. intro Same. repeat apply cancel_label in Same.
  destruct (block_component_head cx b) as (c & rest & Head & Different).
  rewrite Head in Same. injection Same as Eq _. exact (Different Eq).
Qed.

Lemma local_not_shared cx b i t s : local_label cx b i t <> function_label cx s.
Proof.
  unfold local_label, function_label. intro Same. repeat apply cancel_label in Same.
  destruct (block_component_head cx b) as (c & rest & Head & Different).
  rewrite Head in Same. injection Same as Eq _. exact (Different Eq).
Qed.
