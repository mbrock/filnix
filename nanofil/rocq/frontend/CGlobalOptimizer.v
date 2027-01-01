(** The optimizer runs the selected passes in order. Ordinary levels
    need no simplification proof. For levels that simplify functions,
    the same proof covers both callee preparation and the final pass. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Semantics.
From Backend Require Import Pizlonate GetterSource GetterCopies.
From Opt Require Import Provenance OptPromote OptCopy Simplify LocalStorage Inline Opt.
From Frontend Require Import CKeys COptFunctions COptKeys CGetterInput CGlobalTerms CGlobalInput
  CGlobalCode CGlobalRounds CGlobalCopy CGlobalLocal CGlobalPromote.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition simplification := forall filc fn rs, clean fn -> success CGlobalCode.result (simplify_context filc fn rs).
Definition requirement p := match p with
  | PassInlineSimplified | PassInlineWide true _ | PassSimplify => simplification
  | _ => True end.
Definition requirements level := success (Forall requirement) (optimization_passes level).

Lemma prepare : simplification -> preparation true.
Proof.
  intros S filc fn rs K. unfold prepared_func. cbn [negb].
  pose proof (promote filc fn rs K) as P. destruct (promote_context _ _ _) as [[f1 r1]|]; [|exact I].
  pose proof (copy f1 r1 P) as C. destruct (copy_context _ _) as [[f2 r2]|]; [|exact I]. exact (S _ _ _ C).
Qed.

Local Ltac transform H E preserve :=
  let L := fresh "Legacy" in let m := fresh "src" in let A := fresh "All" in let M := fresh in
  let i := fresh "it" in let g := fresh "group" in let K := fresh "Key" in let G := fresh "Group" in
  let h := fresh "tag" in let args := fresh "args" in let R := fresh "Run" in
  destruct (legacy_context _) as [m|] eqn:L; [|discriminate];
  pose proof (CGlobalCode.legacy _ _ H L) as A; clear L H;
  destruct m as [| |? [|[| | |?] [|]]|]; try discriminate; try (destruct (negb _); [discriminate|]);
  match type of E with (match map_option ?step ?items with _ => _ end) = _ =>
    destruct (map_option step items) eqn:M; [|discriminate] end;
  injection E as <-; refine (CGlobalCode.groups _ _ _ (filtered _ _ _ A) M _);
  intros i g K G; destruct i as [| |h args|]; try discriminate; try solve [injection G as <-; now constructor];
  destruct (String.eqb h "func");
  [destruct args as [|? [|? [|? [|? [|? [|]]]]]]; try discriminate;
    match type of G with (match ?run with _ => _ end) = _ =>
      assert (R : success CGlobalCode.result run) by (apply preserve; exact K);
      destruct run as [[? ?]|]; [|discriminate] end;
    injection G as <-; apply CGlobalCode.records; exact R
  |repeat match type of G with (if ?b then _ else _) = _ => destruct b; try discriminate end;
    injection G as <-; now constructor].

Lemma pass p m dst : requirement p -> program m -> optimize_pass p m = Some dst -> program dst.
Proof.
  intros S H E. destruct m as [| |f [|[| | |xs] [|]]|]; try discriminate.
  cbn [optimize_pass] in E. destruct (negb _); [discriminate|]. destruct (_ || _); [now injection E as <- |].
  destruct p; cbn [requirement] in S.
  - exact (small _ _ _ plain H E).
  - exact (small _ _ _ (prepare S) H E).
  - eapply wide; [|exact H|exact E]. destruct prep_simplified; [now apply prepare|apply plain].
  - unfold promote_module in E. transform H E promote.
  - unfold copy_module in E. transform H E copy.
  - unfold simplify_module in E. transform H E S.
  - cbn [local_storage_module] in E. destruct (negb _); [discriminate|]. destruct (_ || _); [now injection E as <- |].
    transform H E local.
Qed.

Theorem optimize_code level m dst : requirements level -> program m -> optimize level m = Some dst -> program dst.
Proof.
  intros S H E. unfold optimize in E. unfold requirements in S. destruct (optimization_passes level); [|discriminate].
  match type of E with ?run = _ => enough (A : success program run) by (rewrite E in A; exact A) end.
  refine (folded requirement _ _ _ _ _ S _); [|exact H].
  intros [src|] p K P; [|exact I]. cbn beta iota zeta. destruct (optimize_pass _ _) eqn:R; [eapply pass; eassumption|exact I].
Qed.

Theorem optimized level m dst : requirements level -> named m -> program m -> optimize level m = Some dst ->
  source atom (needed true) dst.
Proof. intros S K H E. exact (CGlobalInput.input _ _ (optimize_keys _ _ _ K E) (optimize_code _ _ _ S H E)). Qed.

Theorem nonsimplifying inl : requirements (OptO1Full inl SimpNone).
Proof. destruct inl; repeat constructor. Qed.
Theorem ordinary : requirements OptO0 /\ requirements OptO1 /\ requirements OptO1Small.
Proof. repeat constructor. Qed.
