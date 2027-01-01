(** Small inlining uses two rounds. Wide inlining can use an earlier
    output as a callee, so the proof follows both maps in the fold.
    Only simplified inlining also runs the three preparation passes. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Semantics.
From Backend Require Import Pizlonate GetterSource GetterCopies.
From Opt Require Import Provenance Inline.
From Frontend Require Import CGlobalTerms CGlobalInline CGlobalCode.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition preparation prep := forall filc fn rs, clean fn -> success result (prepared_func prep filc fn rs).
Lemma plain : preparation false.
Proof. intros filc fn rs H. exact H. Qed.

Lemma prepare prep m dst : preparation prep -> program m -> prepare_small_module prep m = Some dst -> program dst.
Proof.
  intros S H E. unfold prepare_small_module in E. destruct prep; [|now injection E as <-]. cbn [negb] in E.
  destruct m as [| |f [|[| | |xs] [|]]|]; try discriminate. destruct (negb _); [discriminate|].
  destruct (map_option _ _) eqn:M; [|discriminate]. injection E as <-. refine (groups _ _ _ (filtered _ _ _ H) M _).
  intros i g K G. destruct i as [| |h [|n [|lk [|r [|ps [|[| | |bs] [|]]]]]]|]; try (injection G as <-; now constructor).
  destruct (String.eqb h "func"); [|injection G as <-; now constructor].
  destruct (is_atom _ _); [|injection G as <-; now apply records]. destruct (map_option _ bs); [|discriminate].
  destruct (_ && _); [|injection G as <-; now apply records].
  match type of G with (match ?run with _ => _ end) = _ =>
    assert (R : success result run) by (apply S; exact K); destruct run as [[? ?]|]; [|discriminate] end.
  injection G as <-. apply records. exact R.
Qed.

Lemma small prep m dst : preparation prep -> program m -> inline_module_small prep m = Some dst -> program dst.
Proof.
  intros S H E. unfold inline_module_small in E. destruct (legacy_context _) eqn:L; [|discriminate].
  pose proof (legacy _ _ H L) as K. destruct t as [| |? [|[| | |?] [|]]|]; try discriminate.
  destruct (negb _); [discriminate|]. destruct (map_option _ _); [|discriminate].
  destruct (inline_round _ _ _) eqn:R; [|discriminate]. destruct (prepare_small_module _ _) eqn:P; [|discriminate].
  exact (round _ _ _ _ (prepare _ _ _ S (round _ _ _ _ K R) P) E).
Qed.

Lemma wide prep attrs m dst : preparation prep -> program m -> inline_module_wide prep attrs m = Some dst -> program dst.
Proof.
  intros S H E. unfold inline_module_wide in E. destruct (legacy_context _) eqn:L; [|discriminate].
  pose proof (legacy _ _ H L) as U. destruct t as [| |? [|[| | |?] [|]]|]; try discriminate.
  destruct (negb _); [discriminate|]. destruct (map_option _ _) as [calls|]; [|discriminate].
  match type of E with context [nm_find _ (nm_of_list ?ps)] => set (funcs := nm_of_list ps) in * end.
  assert (F : table clean funcs).
  { apply build, Forall_flat_map. eapply Forall_impl; [|exact (filtered _ (fun i => negb (is_context i)) _ U)].
    intros [| |h [|n [|lk [|r [|ps [|bs [|]]]]]]|] K; try constructor.
    destruct (String.eqb _ _); [constructor; [exact K|constructor]|constructor]. }
  match type of E with (match ?run with _ => _ end) = _ =>
    assert (A : success (fun p => table good (fst p) /\ table result (snd p)) run);
    [|destruct run as [[unused out]|]; [|discriminate]] end.
  - eapply folded with (P:=fun _ => True); [|apply Forall_forall; auto|split; apply empty].
    intros [[cs out]|] n M _; [|exact I]. destruct M as [T M]. cbn beta iota zeta.
    destruct (nm_find n funcs) as [fn|] eqn:N; [|exact I]. pose proof (F _ _ N) as K.
    destruct fn as [| |h [|x [|lk [|r [|ps [|[| | |bs] [|]]]]]]|]; try exact I.
    destruct (map_option _ bs); [|exact I].
    match goal with |- success _ (match ?run with _ => _ end) =>
      assert (R : success result run) by (destruct (_ && _); [apply inline; [exact T|exact K]|exact K]);
      destruct run as [[f1 rs]|]; [|exact I] end.
    match goal with |- success _ (match (match ?cls with _ => _ end) with _ => _ end) => destruct cls end.
    + match goal with |- context [prepared_func ?p ?filc f1 rs] =>
        pose proof (S filc f1 rs R) as P; destruct (prepared_func p filc f1 rs) as [[f2 rs2]|]; [|exact I] end.
      destruct (is_inlinable _ _ _); [destruct (func_term_size f2); [|exact I]|]; split;
        [apply add; [exact T|exact P]|apply add; [exact M|exact P]|exact T|apply add; [exact M|exact P]].
    + split; [exact T|apply add; [exact M|exact R]].
  - destruct (map_option _ _) as [gs|] eqn:G; [|discriminate]. injection E as <-.
    assert (T : Forall code (List.concat gs)).
    { refine (groups _ _ _ (filtered _ _ _ U) G _). intros i g K Y.
      destruct i as [| |h [|n [|lk [|r [|ps [|bs [|]]]]]]|]; try (injection Y as <-; now constructor).
      destruct (String.eqb h "func"); [|injection Y as <-; now constructor].
      destruct (nm_find n out) as [[fn rs]|] eqn:N; [|discriminate]. injection Y as <-. apply records. exact (proj2 A _ _ N). }
    destruct (Bool.eqb _ _); [apply filtered; exact T|exact T].
Qed.
