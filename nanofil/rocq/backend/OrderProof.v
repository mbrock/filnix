(** A frame can hold two temporaries whose names are different
    terms. We prove that sorting the names cannot turn one into
    a duplicate of the other. The comparison used for sorting
    reports equality exactly when the name map does. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax.
From Nanofil Require Validate.
From Backend Require Import Order Plan Abi Layout.
From Backend Require Nfb.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** ## Comparing names

    Every key in a comparison must agree before it can return
    equality. When comparing a list with an application the
    final key distinguishes the two constructors. *)

Local Lemma both_eq x y :
  thenc x y = Datatypes.Eq -> x = Datatypes.Eq /\ y = Datatypes.Eq.
Proof. destruct x; cbn; intuition discriminate. Qed.

Theorem term_compare_eq : forall t u, term_compare t u = Datatypes.Eq -> t = u.
Proof.
  fix IH 1. intros t u H.
  destruct t as [n|a|f ts|ts], u as [m|b|g us|us]; cbn in H; try discriminate.
  - f_equal. now apply Z.compare_eq.
  - f_equal. now apply String.compare_eq_iff.
  - destruct us; discriminate.
  - destruct (both_eq _ _ H) as [_ Keys]. destruct (both_eq _ _ Keys) as [Fg Args].
    apply String.compare_eq_iff in Fg. subst g. f_equal.
    clear H Keys. revert us Args. induction ts as [|t ts Tail]; intros [|u us] Args;
      cbn in Args; try discriminate; [reflexivity|].
    destruct (both_eq _ _ Args) as [A B]. f_equal; [now apply IH|now apply Tail].
  - destruct us as [|u us]; [discriminate|].
    destruct ts as [|a [|b [|c rest]]]; try discriminate.
    repeat apply both_eq in H as [_ H]. discriminate.
  - destruct ts; discriminate.
  - destruct ts; discriminate.
  - destruct ts as [|t ts]; [discriminate|].
    destruct us as [|a [|b [|c rest]]]; try discriminate.
    repeat apply both_eq in H as [_ H]. discriminate.
  - f_equal. revert us H. induction ts as [|t ts Tail]; intros [|u us] H;
      cbn in H; try discriminate; [reflexivity|].
    destruct (both_eq _ _ H) as [A B]. f_equal; [now apply IH|now apply Tail].
Qed.

Local Lemma atom_compare_refl a : atom_compare a a = Datatypes.Eq.
Proof.
  unfold atom_compare. pose proof (String.compare_antisym a a) as H.
  destruct (String.compare a a); [reflexivity|discriminate|discriminate].
Qed.

Theorem term_compare_refl : forall t, term_compare t t = Datatypes.Eq.
Proof.
  fix IH 1. intros [n|a|f ts|ts]; cbn.
  - apply Z.compare_refl.
  - apply atom_compare_refl.
  - rewrite Nat.compare_refl, atom_compare_refl.
    cbn. induction ts as [|t ts Tail]; [reflexivity|].
    cbn. rewrite IH. exact Tail.
  - induction ts as [|t ts Tail]; [reflexivity|].
    cbn. rewrite IH. exact Tail.
Qed.

Theorem term_compare_name t u :
  term_compare t u = Datatypes.Eq <-> name_eqb t u = true.
Proof.
  split.
  - intro E. apply term_compare_eq in E. subst u. apply term_eqb_refl.
  - intro E. apply term_eqb_eq in E. subst u. apply term_compare_refl.
Qed.

(** ## Two parameters with the same Prolog spelling

    A module in NFB can carry distinct tags for a proper
    list and an application in its name table. The first parameter
    below has a list for a name. The second uses the explicit
    application with the same head and tail. *)

Local Definition proper := TList [TInt 0].
Local Definition explicit_cell := TApp "[|]" [TInt 0; TList []].
Local Definition two_parameters :=
  mkFunc (TAtom "two_parameters") (TAtom "export") (RClass P)
    [(P,proper); (P,explicit_cell)] [mkBlock (TAtom "entry") [] [] (JRet (Tmp proper))].

Example two_names_round_trip :
  let m := [IFunc two_parameters] in
  Validate.valid m = Some true /\
  match Nfb.encode m with
  | Some ws => Nfb.decode ws = Some m
  | None => False
  end.
Proof. vm_compute. now split. Qed.

(** Both pointers cross the entry to the function. The frame must
    give them separate address slots and separate [[root]] slots. *)
Example two_parameters_have_slots :
  let m := [IFunc two_parameters] in
  match lower_function (module_symbols m) two_parameters with
  | None => False
  | Some p =>
      let cx := plan_ctx p in
      let x := KTmp proper in
      let y := KTmp explicit_cell in
      match slot cx x, slot cx y, slot cx (KLower x), slot cx (KLower y) with
      | Some a, Some b, Some c, Some d => a <> b /\ c <> d
      | _, _, _, _ => False
      end
  end.
Proof. vm_compute. split; discriminate. Qed.
