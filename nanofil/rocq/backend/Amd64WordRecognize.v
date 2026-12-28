(** The source restriction for the word emitter is
    decidable. We test every instruction and jump and
    count source values for the stack bound. We prove
    both directions so an executable test recognizes
    precisely the domain of the safety theorem. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Amd64WordSubset Amd64WordBudget Amd64WordCompiler.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Instructions and blocks

    A check must refer to the pointer argument. The
    validator decides which proof names are available
    to the loads and stores that follow it. *)

Definition word_inst p i :=
  match i with
  | Let _ A (Check 0 _ _ _) [Tmp x] => name_eqb x p
  | Touch _ | Let _ L (RawLoad LdL _) [Tmp _] | RawStore Wl _ _ (Tmp _) => true
  | _ => false
  end.

Lemma word_inst_spec p i : word_inst p i = true <-> supported_inst p i.
Proof.
  split.
  - destruct i; try discriminate; try solve [intros; constructor].
    + destruct k; try discriminate; destruct o; try discriminate.
      * destruct t; try discriminate.
        destruct args as [|[x| |] [|a rest]]; try discriminate.
        intros. constructor.
      * destruct lo; try discriminate.
        destruct args as [|[x| |] [|a rest]]; try discriminate.
        intro Eq. apply term_eqb_eq in Eq. subst. constructor.
    + destruct w; try discriminate. destruct a; try discriminate. intros. constructor.
  - intro Inst. destruct Inst; try reflexivity. apply term_eqb_refl.
Qed.


Definition word_jump j :=
  match j with
  | JGoto _ | JBranch (Tmp _) _ _ | JRetVoid => true
  | _ => false
  end.

Lemma word_jump_spec j : word_jump j = true <-> supported_jump j.
Proof. destruct j; try destruct v; cbn [word_jump supported_jump]; intuition discriminate. Qed.

Definition word_block_ok p b :=
  match b_phis b with
  | [] => forallb (word_inst p) (b_insts b) && word_jump (b_jump b)
  | _ => false
  end.

Lemma reflect_list {A : Type} (test : A -> bool) (P : A -> Prop) xs :
  (forall x, test x = true <-> P x) -> (forallb test xs = true <-> Forall P xs).
Proof.
  intro Spec. rewrite forallb_forall, Forall_forall. split; intros All x Member;
    apply Spec; exact (All _ Member).
Qed.

Lemma word_block_ok_spec p b : word_block_ok p b = true <-> supported_block p b.
Proof.
  unfold word_block_ok, supported_block. destruct (b_phis b).
  - rewrite andb_true_iff, word_jump_spec, (reflect_list _ _ _ (word_inst_spec p)).
    intuition.
  - intuition discriminate.
Qed.

(** ## The whole function

    The initial pointer argument determines which
    temporary all checks must inspect. One more argument
    can supply a word to store or test in a branch. *)

Definition native_word f :=
  match fn_params f, fn_ret f with
  | [(P,p)], RVoid | [(P,p);(L,_)], RVoid =>
      (word_budget f <=? 2147483647) && forallb (word_block_ok p) (fn_blocks f)
  | _, _ => false
  end.

Theorem native_word_spec f : native_word f = true <-> supported_native f.
Proof.
  unfold native_word, supported_native, fits_budget, supported_function.
  split.
  - destruct (fn_params f) as [|[k p] ps]; [discriminate|].
    destruct k; try discriminate. destruct ps as [|[k x] tail].
    + destruct (fn_ret f); try discriminate. rewrite andb_true_iff, Z.leb_le,
        (reflect_list _ _ _ (word_block_ok_spec p)).
      intros [Fits Blocks]. split; [exact Fits|]. exists p. split; [now left|auto].
    + destruct k; try discriminate. destruct tail; try discriminate.
      destruct (fn_ret f); try discriminate. rewrite andb_true_iff, Z.leb_le,
        (reflect_list _ _ _ (word_block_ok_spec p)).
      intros [Fits Blocks]. split; [exact Fits|]. exists p. split; [right; now exists x|auto].
  - intros [Fits [p [Params [Ret Blocks]]]]. rewrite Ret.
    destruct Params as [->|[x ->]]; rewrite andb_true_iff, Z.leb_le,
      (reflect_list _ _ _ (word_block_ok_spec p)); auto.
Qed.

Definition recognized_item it :=
  match it with
  | IFunc f => native_word f
  | _ => true
  end.

Definition recognized_module md := forallb recognized_item md.

Theorem recognized_module_spec md : recognized_module md = true <-> native_functions md.
Proof.
  unfold recognized_module, native_functions. rewrite forallb_forall. split.
  - intros Test f Fn. apply native_word_spec. exact (Test _ Fn).
  - intros All it Member. destruct it; try reflexivity. apply native_word_spec. now apply All.
Qed.
