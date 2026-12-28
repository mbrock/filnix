(** We prove that the names in one source file
    keep the functions' assembly labels apart.
    A function emits a fast entry, a getter and
    an object. Its private labels start with the
    function name between a fixed prefix and a dot.
    A source name without dots makes this boundary
    unambiguous. *)

From Stdlib Require Import List String Ascii Bool ZArith.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Text Asm Layout Amd64Labels.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** ## Separating fields

    Two parts of a label meet at a separator. We
    recover both fields by requiring the first to
    omit that separator. This works for the function
    name in a private label and the signature number
    in the symbol for a fast entry. *)

Fixpoint excludes (separator : ascii) (s : string) :=
  match s with
  | EmptyString => true
  | String c rest => negb (Ascii.eqb c separator) && excludes separator rest
  end.

Lemma split_fields sep x y a b :
  excludes sep x = true -> excludes sep y = true ->
  x ++ String sep a = y ++ String sep b -> x = y /\ a = b.
Proof.
  revert y. induction x as [|c x IH]; intros [|d y] Left Right Eq.
  - now injection Eq as ->.
  - injection Eq as <- _. cbn [excludes] in Right.
    rewrite Ascii.eqb_refl in Right. discriminate.
  - injection Eq as -> _. cbn [excludes] in Left.
    rewrite Ascii.eqb_refl in Left. discriminate.
  - injection Eq as <- Eq. apply andb_true_iff in Left as [_ Left].
    apply andb_true_iff in Right as [_ Right]. destruct (IH _ Left Right Eq) as [-> ->]. now split.
Qed.

Lemma excludes_append c x y :
  excludes c x = true -> excludes c y = true -> excludes c (x ++ y) = true.
Proof.
  induction x as [|a x IH]; [auto|].
  cbn [excludes String.append]. rewrite !andb_true_iff. intuition.
Qed.

Definition nondecimal c := forallb (excludes c) ("-" :: "?" :: digit_texts).

Lemma decimal_digit c d : nondecimal c = true -> excludes c (digit d) = true.
Proof.
  unfold nondecimal. rewrite forallb_forall. intro Safe.
  apply Safe. right. unfold digit. destruct (Nat.lt_ge_cases d (List.length digit_texts)) as [Lt|Ge].
  - right. now apply nth_In.
  - rewrite nth_overflow by exact Ge. now left.
Qed.

Lemma decimal_digits c fuel n acc :
  nondecimal c = true -> excludes c acc = true -> excludes c (digits fuel n acc) = true.
Proof.
  intro Safe. revert n acc. induction fuel as [|fuel IH]; intros n acc Read; [exact Read|].
  cbn [digits]. destruct (Z.div_eucl n ten) as [q r]. destruct (q =? 0).
  - apply excludes_append; [now apply decimal_digit|exact Read].
  - apply IH, excludes_append; [now apply decimal_digit|exact Read].
Qed.

Theorem decimal_excludes c n : nondecimal c = true -> excludes c (decimal n) = true.
Proof.
  intro Safe. unfold decimal. destruct (n <? 0).
  - apply excludes_append.
    + unfold nondecimal in Safe. rewrite forallb_forall in Safe. apply Safe. now left.
    + apply decimal_digits; [exact Safe|reflexivity].
  - apply decimal_digits; [exact Safe|reflexivity].
Qed.

Lemma signature_field sig : excludes "_"%char (decimal sig) = true.
Proof. apply decimal_excludes. reflexivity. Qed.

(** ## The owner of a label

    We classify the strings the emitter uses for
    a function. Internal labels can have any suffix,
    including an encoded block name or a check size.
    We need no restriction on the spelling of a
    block name. *)

Definition internal_label n tail := ".L" ++ n ++ "." ++ tail.

Inductive owns (n : string) : string -> Prop :=
| OwnLocal tail : owns n (internal_label n tail)
| OwnEntry sig : owns n (impl_symbol sig n)
| OwnGetter : owns n (getter_symbol n)
| OwnObject : owns n (function_object_symbol n).

Lemma own_special cx tag : owns (cx_name cx) (special_label cx tag).
Proof. exact (OwnLocal _ ("." ++ tag)). Qed.

Theorem owner_unique n m label :
  excludes "."%char n = true -> excludes "."%char m = true ->
  owns n label -> owns m label -> n = m.
Proof.
  intros N M Left Right. destruct Left as [a|s| |].
  all: inversion Right; try discriminate; try reflexivity.
  - symmetry. exact (proj1 (split_fields _ _ _ _ _ M N H0)).
  - symmetry. exact (proj2 (split_fields _ _ _ _ _ (signature_field _) (signature_field _) H0)).
Qed.


(** ## Names reserved for data

    The data emitter generates private labels with
    a common prefix. A function can avoid that part
    of the namespace just by staying clear of the
    prefix. We allow a data item to define its own
    getter and an initializer to define its own
    forwarder. *)

Inductive defines (n : string) : string -> Prop :=
| PublicName s : owns n s -> defines n s
| DataPrivate suffix : defines n (".Lpizlonated" ++ suffix)
| DataStorage suffix : defines n ("pizlonatedD" ++ suffix)
| ThreadStorage suffix : defines n ("pizlonatedTP_" ++ suffix).

Lemma reserved_prefix n w a b :
  excludes "."%char w = true ->
  n ++ String "."%char a = w ++ b -> prefix w n = true.
Proof.
  revert w. induction n as [|c n IH]; intros [|d w] Clean Eq; try reflexivity.
  - injection Eq as <- _. discriminate.
  - injection Eq as <- Eq. apply andb_true_iff in Clean as [_ Rest].
    cbn [prefix]. destruct (ascii_dec c c); [exact (IH _ Rest Eq)|contradiction].
Qed.

Lemma separate_symbols n m s :
  excludes "."%char n = true -> excludes "."%char m = true ->
  prefix "pizlonated" n = false -> owns n s -> defines m s -> n = m.
Proof.
  intros N M Free Own Def. destruct Def as [s Other|suffix|suffix|suffix].
  - exact (owner_unique _ _ _ N M Own Other).
  - inversion Own. exfalso. rewrite (reserved_prefix n "pizlonated" tail suffix eq_refl H0) in Free.
    discriminate.
  - inversion Own.
  - inversion Own.
Qed.

(** ## Classifying a sequence of lines

    The property concerns only symbolic definitions.
    It therefore distributes over the concatenation
    operations used throughout the emitter. *)

Definition labels_obey (P : string -> Prop) ls := Forall P (symbolic_labels ls).

Lemma labels_append P xs ys :
  labels_obey P (xs ++ ys)%list <-> labels_obey P xs /\ labels_obey P ys.
Proof. unfold labels_obey. now rewrite symbolic_labels_app, Forall_app. Qed.

Lemma labels_collect {A : Type} P (emit : A -> list line) xs :
  (forall x, In x xs -> labels_obey P (emit x)) ->
  labels_obey P (flat_map emit xs).
Proof.
  intro Each. induction xs as [|x xs IH]; [constructor|].
  apply labels_append. split; [apply Each; now left|].
  exact (IH (fun a H => Each a (or_intror H))).
Qed.

Lemma labels_weaken P Q ls :
  (forall s, P s -> Q s) -> labels_obey P ls -> labels_obey Q ls.
Proof. intros Step H. now apply Forall_impl with (P := P). Qed.
