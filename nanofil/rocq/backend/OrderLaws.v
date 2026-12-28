(** A temporary's name can be any Prolog term.
    We prove that the order the frame allocator
    uses on names is transitive, including the case
    of a proper list compared with an explicit
    application of the list constructor. *)

From Stdlib Require Import List String Bool ZArith Lia Structures.OrdersEx.
From Nanofil Require Import Term.
From Backend Require Import Order OrderProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition chain a b c :=
  a <> Gt -> b <> Gt -> c = thenc a b.

Lemma chain_then a b c x y z :
  chain a b c -> chain x y z ->
  chain (thenc a x) (thenc b y) (thenc c z).
Proof.
  unfold chain. intros Outer Inner. destruct a,b; cbn; intros First Second; try contradiction.
  all: rewrite (Outer ltac:(discriminate) ltac:(discriminate)); cbn; try reflexivity.
  - now apply Inner.
  - destruct x; cbn; congruence.
Qed.

Definition ordered_at {A : Type} (cmp : A -> A -> comparison) x :=
  (forall y, cmp x y = CompOpp (cmp y x)) /\
  (forall y z, chain (cmp x y) (cmp y z) (cmp x z)).

Lemma exact_order {A : Type} (cmp : A -> A -> comparison) :
  (forall x y, cmp x y = CompOpp (cmp y x)) ->
  (forall x y, cmp x y = Datatypes.Eq -> x = y) ->
  (forall x y z, cmp x y = Lt -> cmp y z = Lt -> cmp x z = Lt) ->
  forall x, ordered_at cmp x.
Proof.
  intros Reverse Equal Trans x. split; [apply Reverse|].
  intros y z. unfold chain.
  destruct (cmp x y) eqn:First; [apply Equal in First; now subst y| |contradiction].
  destruct (cmp y z) eqn:Last; [apply Equal in Last; now subst z| |contradiction].
  intros _ _. exact (Trans _ _ _ First Last).
Qed.


Lemma atoms_ordered x : ordered_at atom_compare x.
Proof.
  apply exact_order.
  - exact String.compare_antisym.
  - exact String.compare_eq_iff.
  - exact (@RelationClasses.StrictOrder_Transitive string String_as_OT.lt String_as_OT.lt_strorder).
Qed.

Lemma numbers_ordered x : ordered_at Nat.compare x.
Proof.
  apply exact_order.
  - intros n m. apply Nat.compare_antisym.
  - exact Nat.compare_eq.
  - intros a b c H K. apply Nat.compare_lt_iff in H,K. apply Nat.compare_lt_iff. lia.
Qed.

Lemma integers_ordered x : ordered_at Z.compare x.
Proof.
  apply exact_order.
  - intros n m. apply Z.compare_antisym.
  - exact Z.compare_eq.
  - intros a b c H K. exact (Z.lt_trans _ _ _ H K).
Qed.

Lemma reverse_then a b x y :
  a = CompOpp b -> x = CompOpp y -> thenc a x = CompOpp (thenc b y).
Proof. intros -> ->. now destruct b. Qed.

Fixpoint lexicographic (xs ys : list term) :=
  match xs,ys with
  | [],[] => Eq
  | [],_ => Lt
  | _,[] => Gt
  | x :: tx, y :: ty => thenc (term_compare x y) (lexicographic tx ty)
  end.

Lemma arguments_ordered xs :
  Forall (ordered_at term_compare) xs -> ordered_at lexicographic xs.
Proof.
  intros Items. induction Items as [|x xs [Reverse Trans] Rest [Back More]].
  - split; [intros []; reflexivity|]. intros [] []; unfold chain; cbn; intuition discriminate.
  - split.
    + intros [|y ys]; [reflexivity|]. cbn [lexicographic]. now apply reverse_then.
    + intros [|y ys] [|z zs]; try solve [unfold chain; cbn; intuition discriminate].
      cbn [lexicographic]. now apply chain_then.
Qed.


(** ## Lists and compounds

    A nonempty proper list is a two-argument
    compound for ordering purposes. If the names
    and arguments tie, its final tag puts it before
    an explicit application with the same spelling. *)

Inductive key :=
| IntegerKey (z : Z)
| EmptyKey
| AtomKey (s : string)
| CompoundKey (f : string) (args : list term) (tag : nat).

Definition view t :=
  match t with
  | TInt z => IntegerKey z
  | TList [] => EmptyKey
  | TAtom s => AtomKey s
  | TList (h :: tail) => CompoundKey "[|]" [h; TList tail] 0
  | TApp f args => CompoundKey f args 1
  end.

Definition keys a b :=
  match a,b with
  | IntegerKey z, IntegerKey w => Z.compare z w
  | IntegerKey _, _ => Lt
  | _, IntegerKey _ => Gt
  | EmptyKey, EmptyKey => Eq
  | EmptyKey, _ => Lt
  | _, EmptyKey => Gt
  | AtomKey s, AtomKey t => atom_compare s t
  | AtomKey _, _ => Lt
  | _, AtomKey _ => Gt
  | CompoundKey f xs x, CompoundKey g ys y =>
      thenc (Nat.compare (List.length xs) (List.length ys))
        (thenc (atom_compare f g)
          (thenc (lexicographic xs ys) (Nat.compare x y)))
  end.

Lemma thenc_eq a : thenc a Eq = a.
Proof. now destruct a. Qed.

Lemma thenc_right a b c : thenc (thenc a b) c = thenc a (thenc b c).
Proof. now destruct a. Qed.

Lemma explicit_keys a b : term_compare a b = keys (view a) (view b).
Proof.
  destruct a as [z|s|f xs|[|x xs]], b as [w|t|g ys|[|y ys]]; try reflexivity.
  - cbn [keys view]. rewrite Nat.compare_refl, thenc_eq. reflexivity.
  - destruct xs as [|u [|v [|r xs]]]; try reflexivity.
    cbn [keys view List.length lexicographic]. rewrite !thenc_right. reflexivity.
  - destruct ys as [|u [|v [|r ys]]]; try reflexivity.
    cbn [keys view List.length lexicographic]. rewrite !thenc_right. reflexivity.
  - cbn [keys view List.length lexicographic]. rewrite !thenc_eq. reflexivity.
Qed.


Lemma chain_low a : chain a Lt Lt.
Proof. unfold chain. destruct a; intros; try contradiction; reflexivity. Qed.

Lemma ordered_key a :
  (match a with
   | CompoundKey _ xs _ => Forall (ordered_at term_compare) xs
   | _ => True
   end) -> ordered_at keys a.
Proof.
  intro Ready. split.
  - intros b. destruct a,b; try reflexivity.
    + apply (proj1 (integers_ordered _)).
    + apply (proj1 (atoms_ordered _)).
    + cbn [keys]. apply reverse_then; [apply (proj1 (numbers_ordered _))|].
      apply reverse_then; [apply (proj1 (atoms_ordered _))|].
      apply reverse_then; [apply (proj1 (arguments_ordered _ Ready))|apply (proj1 (numbers_ordered _))].
  - intros b c. destruct a,b,c; cbn [keys]; try solve [apply chain_low | unfold chain; intros; first [contradiction|reflexivity]].
    + apply (proj2 (integers_ordered _)).
    + apply (proj2 (atoms_ordered _)).
    + apply chain_then; [apply (proj2 (numbers_ordered _))|].
      apply chain_then; [apply (proj2 (atoms_ordered _))|].
      apply chain_then; [apply (proj2 (arguments_ordered _ Ready))|apply (proj2 (numbers_ordered _))].
Qed.

Lemma view_ordered a : ordered_at keys (view a) -> ordered_at term_compare a.
Proof.
  intros [Back More]. split.
  - intro b. rewrite !explicit_keys. apply Back.
  - intros b c. rewrite !explicit_keys. apply More.
Qed.

Theorem term_ordered : forall t, ordered_at term_compare t.
Proof.
  fix IH 1. intros [z|s|f args|xs].
  - apply view_ordered, ordered_key. exact I.
  - apply view_ordered, ordered_key. exact I.
  - apply view_ordered, ordered_key. cbn [view].
    induction args as [|x xs Tail]; [constructor|]. constructor; [apply IH|exact Tail].
  - induction xs as [|x xs Tail]; apply view_ordered, ordered_key; [exact I|].
    constructor; [apply IH|]. constructor; [exact Tail|constructor].
Qed.

Theorem term_reverse x y : term_compare x y = CompOpp (term_compare y x).
Proof. apply (proj1 (term_ordered x)). Qed.

Theorem term_earlier x y z :
  term_compare x y = Lt -> term_compare y z = Lt -> term_compare x z = Lt.
Proof.
  intros First Second.
  pose proof (proj2 (term_ordered x) y z) as More. unfold chain in More.
  rewrite First, Second in More. apply More; discriminate.
Qed.
