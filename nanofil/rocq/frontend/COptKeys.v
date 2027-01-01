(** The optimization driver can run a fixed level or a list of
    passes. We prove that every pass keeps the definition keys atomic.
    In particular, wide inlining can reorder functions and remove
    unused ones, so we follow the functions through its output map. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Semantics.
From Backend Require Import Pizlonate GetterSource GetterCopies.
From Opt Require Import Provenance OptPromote OptCopy Simplify LocalStorage Inline Opt.
From Frontend Require Import CKeys COptFunctions.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Local Ltac start H E :=
  let L := fresh "Legacy" in let m := fresh "src" in let A := fresh "All" in
  destruct (legacy_context _) as [m|] eqn:L; [|discriminate];
  pose proof (legacy _ _ H L) as A; clear L H; rename A into H;
  destruct m as [| |? [|[| | |?] [|]]|]; try discriminate.

Local Ltac output H E :=
  let M := fresh in
  match type of E with (match map_option ?step ?code with _ => _ end) = _ =>
    destruct (map_option step code) eqn:M; [|discriminate] end;
  injection E as <-; refine (groups _ _ _ (filtered _ _ _ H) M _).

Local Ltac transform H E preserve :=
  let i := fresh "it" in let g := fresh "group" in let K := fresh "Key" in let G := fresh "Group" in
  let h := fresh "tag" in let args := fresh "args" in let R := fresh "Run" in
  start H E; try (destruct (negb _); [discriminate|]); output H E;
  intros i g K G; destruct i as [| |h args|]; try discriminate; try solve [injection G as <-; now constructor];
  destruct (String.eqb h "func");
  [destruct args as [|? [|? [|? [|? [|? [|]]]]]]; try discriminate;
    match type of G with (match ?run with _ => _ end) = _ =>
      assert (R : success ok run) by (apply preserve; exact K);
      destruct run as [[? ?]|]; [|discriminate] end;
    injection G as <-; apply records; exact R
  |repeat match type of G with (if ?b then _ else _) = _ => destruct b; try discriminate end;
    injection G as <-; now constructor].

Lemma promote_keys m dst : named m -> promote_module m = Some dst -> named dst.
Proof. intros H E. unfold promote_module in E. transform H E promoted. Qed.
Lemma copy_keys m dst : named m -> copy_module m = Some dst -> named dst.
Proof. intros H E. unfold copy_module in E. transform H E copied. Qed.
Lemma simplify_keys m dst : named m -> simplify_module m = Some dst -> named dst.
Proof. intros H E. unfold simplify_module in E. transform H E simplified. Qed.
Lemma local_keys m dst : named m -> local_storage_module m = Some dst -> named dst.
Proof.
  intros H E. destruct m as [| |f [|[| | |xs] [|]]|]; try discriminate.
  cbn [local_storage_module] in E. destruct (negb _); [discriminate|]. destruct (_ || _); [now injection E as <- |].
  transform H E local.
Qed.

Lemma prepare_keys prep m dst : named m -> prepare_small_module prep m = Some dst -> named dst.
Proof.
  intros H E. unfold prepare_small_module in E. destruct (negb prep); [now injection E as <- |].
  destruct m as [| |f [|[| | |xs] [|]]|]; try discriminate. destruct (negb _); [discriminate|]. output H E.
  intros i g K G. destruct i as [| |h [|n [|lk [|r [|ps [|[| | |bs] [|]]]]]]|]; try (injection G as <-; now constructor).
  destruct (String.eqb h "func"); [|injection G as <-; now constructor].
  destruct (is_atom _ _); [|injection G as <-; now apply records]. destruct (map_option _ bs); [|discriminate].
  destruct (_ && _); [|injection G as <-; now apply records].
  match type of G with (match ?run with _ => _ end) = _ =>
    assert (R : success ok run) by (apply prepared; exact K); destruct run as [[? ?]|]; [|discriminate] end.
  injection G as <-. apply records. exact R.
Qed.

Lemma round_keys round sizes m dst : named m -> inline_round round sizes m = Some dst -> named dst.
Proof.
  intros H E. destruct m as [| |f [|[| | |xs] [|]]|]; try discriminate.
  cbn [inline_round] in E. destruct (negb _); [discriminate|]. destruct (map_option _ (filter _ _)); [|discriminate].
  output H E. intros i g K G. destruct i as [| |h [|n [|lk [|r [|ps [|bs [|]]]]]]|]; try (injection G as <-; now constructor).
  destruct (String.eqb h "func"); [|injection G as <-; now constructor]. destruct (nm_find n sizes); [|discriminate].
  destruct (eligible_caller _ _ _); [|injection G as <-; now apply records].
  match type of G with (match ?run with _ => _ end) = _ =>
    assert (R : success ok run) by (apply inline; exact K); destruct run as [[? ?]|]; [|discriminate] end.
  injection G as <-. apply records. exact R.
Qed.

Lemma small_keys prep m dst : named m -> inline_module_small prep m = Some dst -> named dst.
Proof.
  intros H E. unfold inline_module_small in E. start H E. destruct (negb _); [discriminate|].
  destruct (map_option _ _); [|discriminate]. destruct (inline_round _ _ _) eqn:R; [|discriminate].
  destruct (prepare_small_module _ _) eqn:P; [|discriminate].
  exact (round_keys _ _ _ _ (prepare_keys _ _ _ (round_keys _ _ _ _ H R) P) E).
Qed.

Lemma wide_keys prep attrs m dst : named m -> inline_module_wide prep attrs m = Some dst -> named dst.
Proof.
  intros H E. unfold inline_module_wide in E. start H E. destruct (negb _); [discriminate|].
  destruct (map_option _ _) as [calls|]; [|discriminate].
  match type of E with context [nm_find _ (nm_of_list ?ps)] =>
    set (funcs := nm_of_list ps) in * end.
  assert (F : table key funcs).
  { apply build, Forall_flat_map. eapply Forall_impl; [|exact (filtered _ (fun i => negb (is_context i)) _ H)].
    intros [| |h [|n [|lk [|r [|ps [|bs [|]]]]]]|] K; try constructor.
    destruct (String.eqb _ _); [constructor; [exact K|constructor]|constructor]. }
  match type of E with (match ?run with _ => _ end) = _ =>
    assert (A : success (fun p => table ok (snd p)) run);
    [|destruct run as [[unused out]|]; [|discriminate]] end.
  - eapply folded with (P:=fun _ => True); [|apply Forall_forall; auto|apply empty].
    intros [[cs out]|] n M _; [|exact I]. cbn beta iota zeta.
    destruct (nm_find n funcs) as [fn|] eqn:N; [|exact I]. pose proof (F _ _ N) as K.
    destruct fn as [| |h [|x [|lk [|r [|ps [|[| | |bs] [|]]]]]]|]; try exact I.
    destruct (map_option _ bs); [|exact I].
    match goal with |- success _ (match ?run with _ => _ end) =>
      assert (R : success ok run) by (destruct (_ && _); [apply inline; exact K|exact K]);
      destruct run as [[f1 rs]|]; [|exact I] end.
    match goal with |- success _ (match (match ?cls with _ => _ end) with _ => _ end) => destruct cls end.
    + match goal with |- context [prepared_func ?p ?filc f1 rs] =>
        pose proof (prepared p filc f1 rs R) as P; destruct (prepared_func p filc f1 rs) as [[f2 rs2]|]; [|exact I] end.
      destruct (is_inlinable _ _ _); [destruct (func_term_size f2); [|exact I]|]; apply add; [exact M|exact P|exact M|exact P].
    + apply add; [exact M|exact R].
  - destruct (map_option _ _) as [gs|] eqn:G; [|discriminate]. injection E as <-.
    assert (T : keys (List.concat gs)).
    { refine (groups _ _ _ (filtered _ _ _ H) G _). intros i g K Y.
      destruct i as [| |h [|n [|lk [|r [|ps [|bs [|]]]]]]|]; try (injection Y as <-; now constructor).
      destruct (String.eqb h "func"); [|injection Y as <-; now constructor].
      destruct (nm_find n out) as [[fn rs]|] eqn:N; [|discriminate]. injection Y as <-. apply records. exact (A _ _ N). }
    destruct (Bool.eqb _ _); [apply filtered; exact T|exact T].
Qed.

Lemma pass_keys p m dst : named m -> optimize_pass p m = Some dst -> named dst.
Proof.
  intros H E. destruct m as [| |f [|[| | |xs] [|]]|]; try discriminate.
  cbn [optimize_pass] in E. destruct (negb _); [discriminate|]. destruct (_ || _); [now injection E as <- |].
  destruct p; [eapply small_keys|eapply small_keys|eapply wide_keys|eapply promote_keys|eapply copy_keys|
    eapply simplify_keys|eapply local_keys]; eassumption.
Qed.

Theorem optimize_keys level m dst : named m -> optimize level m = Some dst -> named dst.
Proof.
  intros H E. unfold optimize in E. destruct (optimization_passes level); [|discriminate].
  match type of E with ?run = _ => enough (A : success named run) by (rewrite E in A; exact A) end.
  eapply folded with (P:=fun _ => True); [|apply Forall_forall; auto|exact H].
  intros [src|] p K _; [|exact I]. cbn beta iota zeta. destruct (optimize_pass _ _) eqn:P; [eapply pass_keys; eassumption|exact I].
Qed.
