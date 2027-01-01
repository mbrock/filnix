(** The optimizer can change a function body and its source records.
    Each function it returns still has an atom for a name if the
    original did. This includes the preparation of inline candidates. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Semantics.
From Backend Require Import Pizlonate Promote GetterSource GetterCopies.
From Opt Require Import Provenance OptPromote OptCopy Simplify LocalStorage Inline.
From Frontend Require Import CKeys.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition named m := match m with TApp _ [TList xs] => keys xs | _ => True end.
Definition ok (p : term * list term) := key (fst p).

Local Ltac body fn :=
  intros K; destruct fn as [| |f [|n [|l [|r [|[| | |ps] [|[| | |bs] [|]]]]]]|]; try exact I;
  repeat match goal with
  | |- success _ (match ?x with _ => _ end) => destruct x; try exact I; try exact K
  end.

Lemma promoted filc fn rs : key fn -> success ok (promote_context filc fn rs).
Proof.
  unfold promote_context. generalize promotable split_words_ctx promote_roots_ctx.
  intros analyze split roots. body fn.
Qed.
Lemma copied fn rs : key fn -> success ok (copy_context fn rs).
Proof. unfold copy_context. body fn. Qed.
Lemma simplified filc fn rs : key fn -> success ok (simplify_context filc fn rs).
Proof.
  unfold simplify_context. generalize fold_rounds dead_code merge_blocks trivial_phis_simp.
  intros rounds dead merge phis. body fn.
Qed.
Lemma local fn rs : key fn -> success ok (local_context fn rs).
Proof. unfold local_context. body fn. Qed.
Lemma inline rt tag policy orig callees fn rs : key fn -> success ok (inline_func rt tag policy orig callees fn rs).
Proof. unfold inline_func. body fn. Qed.

Lemma prepared prep filc fn rs : key fn -> success ok (prepared_func prep filc fn rs).
Proof.
  intro K. unfold prepared_func. destruct (negb prep); [exact K|].
  pose proof (promoted filc fn rs K) as P. destruct (promote_context _ _ _) as [[f1 r1]|]; [|exact I].
  pose proof (copied f1 r1 P) as C. destruct (copy_context _ _) as [[f2 r2]|]; [|exact I].
  now apply simplified.
Qed.

Lemma records fn rs : key fn -> keys (with_context fn rs).
Proof.
  intro K. unfold with_context. destruct rs; [now constructor|].
  destruct fn as [| |f [|n [|l [|r [|ps [|bs [|]]]]]]|]; try now constructor.
  destruct (String.eqb _ _); constructor; [exact K|constructor; [exact K|constructor]|exact K|constructor].
Qed.

Lemma groups xs f ys : keys xs -> map_option f xs = Some ys ->
  (forall i group, key i -> f i = Some group -> keys group) -> keys (List.concat ys).
Proof.
  intros A E Step. apply Forall_concat. exact (mapped key keys _ _ _ Step A E).
Qed.

Lemma legacy src dst : named src -> legacy_context src = Some dst -> named dst.
Proof.
  intros H E. destruct src as [| |f [|[| | |xs] [|]]|]; try discriminate.
  cbn [legacy_context] in E. destruct (negb _); [discriminate|]. destruct (_ || _); [now injection E as <- |].
  destruct (map_option _ _) eqn:M; [|discriminate]. injection E as <-. refine (groups _ _ _ H M _).
  intros i g K G. destruct i as [| |h args|]; try (injection G as <-; now constructor).
  destruct (String.eqb h "func").
  - destruct args as [|n [|lk [|r [|ps [|[| | |bs] [|]]]]]]; try discriminate.
    destruct (map_option _ bs); [|discriminate]. destruct (legacy_blocks _ _) as [[[? ?] ?] ?].
    injection G as <-. apply records. exact K.
  - destruct (String.eqb h "context"); [destruct (arity _ _); [|discriminate]|]; injection G as <-; now constructor.
Qed.
