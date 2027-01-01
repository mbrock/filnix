(** A conversion can invoke arithmetic on the components of a complex
    number. Arithmetic can in turn convert its operands. We prove that
    both operations preserve the enclosing scope at every recursion depth. *)
From Stdlib Require Import List String Bool ZArith Arith.
From Nanofil Require Import Term Maps.
From Frontend Require Import CAst CPp CTypeAst CTypes CLowerState CLowerScope CScopeMemory.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma product x y s : unchanged s (l_product x y s).
Proof. unfold l_product. follow. Qed.
Lemma integer a b v s : unchanged s (int_convert a b v s).
Proof. unfold int_convert. follow. Qed.
Lemma parts v c s : keeps s (cx_parts v c s).
Proof. unfold cx_parts. follow. Qed.
Lemma truth v c s : keeps s (truth_val v c s).
Proof. unfold truth_val. follow. Qed.
#[export] Hint Resolve product integer parts truth : scope_steps.

Lemma dimensions n : forall t c s, keeps s (extent_aux n t c s).
Proof. induction n; intros; cbn [extent_aux]; follow. Qed.
Lemma size t c s : keeps s (extent t c s).
Proof. unfold extent. apply dimensions. Qed.
#[export] Hint Resolve size : scope_steps.
Lemma difference a b t c s : keeps s (ptr_diff a b t c s).
Proof. unfold ptr_diff. follow. Qed.
Lemma addition o a t i conv c s : (forall v ty u, keeps u (conv v ty u)) ->
  keeps s (ptr_offset o a t i conv c s).
Proof. intro K. unfold ptr_offset. follow. Qed.
#[export] Hint Resolve difference addition : scope_steps.

(** Each vector loop consumes one lane at a time. Each recursive
    operation on that lane has less fuel than the enclosing operator. *)
#[local] Hint Extern 1 (keeps ?s (?loop ?xs ?ys (@nil term) ?s)) =>
  let L := fresh "L" in let us := fresh "us" in
  assert (L : forall us vs acc t, keeps t (loop us vs acc t));
  [intro us; induction us; intros; follow|apply L] : scope_steps.
#[local] Hint Extern 1 (keeps ?s (?loop ?xs (@nil term) ?s)) =>
  let L := fresh "L" in let us := fresh "us" in
  assert (L : forall us acc t, keeps t (loop us acc t));
  [intro us; induction us; intros; follow|apply L] : scope_steps.

Definition conversions n := forall v t s, keeps s (convert_f n v t s).
Definition complex_ops n := forall t x y s, keeps s (cx_made_f n t x y s).
Definition unary_ops n := forall o v c s, keeps s (unary_f n o v c s).
Definition binary_ops n := forall o x y c s, keeps s (binary_f n o x y c s).

Lemma next_conversion n : conversions n -> complex_ops n -> binary_ops n -> conversions (S n).
Proof.
  unfold conversions, complex_ops, binary_ops. intros C X B [v t] ty s.
  cbn [convert_f]. cbv beta iota zeta.
  (* Prove the shared scalar fallback once before splitting the destination type. *)
  match goal with |- context [match ?e with Some x => LOk x s | None => ?body end] =>
    assert (K : keeps s body); [follow|revert K; case body;
      [intros a u H; specialize (H a u eq_refl)|intros]] end.
  all: follow.
Qed.
Lemma next_complex n : conversions n -> complex_ops (S n).
Proof. unfold conversions, complex_ops. intros C t x y s. cbn [cx_made_f]. follow. Qed.
Lemma next_unary n : conversions n -> complex_ops n -> unary_ops n -> unary_ops (S n).
Proof. unfold conversions, complex_ops, unary_ops. intros C X U o v c s. cbn [unary_f]. follow. Qed.
Lemma next_binary n : conversions n -> complex_ops n -> unary_ops n -> binary_ops n -> binary_ops (S n).
Proof.
  unfold conversions, complex_ops, unary_ops, binary_ops. intros C X U B o x y c s.
  cbn [binary_f]. follow.
Qed.

Theorem arithmetic n : conversions n /\ complex_ops n /\ unary_ops n /\ binary_ops n.
Proof.
  induction n as [|n [C [X [U B]]]].
  - unfold conversions, complex_ops, unary_ops, binary_ops. repeat split; intros; apply error.
  - repeat split; auto using next_conversion, next_complex, next_unary, next_binary.
Qed.
Lemma convert_f_keeps n : conversions n.
Proof. exact (proj1 (arithmetic n)). Qed.
Lemma cx_made_f_keeps n : complex_ops n.
Proof. exact (proj1 (proj2 (arithmetic n))). Qed.
Lemma unary_f_keeps n : unary_ops n.
Proof. exact (proj1 (proj2 (proj2 (arithmetic n)))). Qed.
Lemma binary_f_keeps n : binary_ops n.
Proof. exact (proj2 (proj2 (proj2 (arithmetic n)))). Qed.
