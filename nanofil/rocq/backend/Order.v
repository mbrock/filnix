(** The backend sorts names when it assigns slots, computes live
    ranges and collects thunks. It follows Prolog's term order so
    the two compilers agree on the order of the resulting plans.

    The native IR also admits two distinct ways to spell a list
    cell. A proper list and an application with functor `[|]` can
    have the same head and tail. The name map distinguishes them,
    so a sort that removes duplicates must distinguish them too. *)

From Stdlib Require Import String ZArith List Ascii.
From Nanofil Require Import Term.
Import ListNotations.

(** ## Comparing

    Integers come first, then the empty list, then atoms and then
    compounds. Compounds compare by arity, functor and arguments.
    If those all agree, the proper list precedes the explicit
    application. *)

(** The order of two atoms' names: by character code, a prefix
    first. Extract.v makes it OCaml's comparison of strings. *)
Definition atom_compare (a b : string) : comparison := String.compare a b.

(** [c], or [d] if c finds its two sides equal: one more key of a
    comparison by several. *)
Definition thenc (c d : comparison) : comparison :=
  match c with Eq => d | _ => c end.

(** As `compare(Order, T, U)`: the standard order of the terms t and
    u. *)
Fixpoint term_compare (t u : term) {struct t} : comparison :=
  let fix args_compare (ts us : list term) {struct ts} : comparison :=
    match ts, us with
    | [], [] => Eq
    | [], _ :: _ => Lt
    | _ :: _, [] => Gt
    | t' :: ts', u' :: us' => thenc (term_compare t' u') (args_compare ts' us')
    end in
  (* The list ts against the term u. *)
  let fix list_compare (ts : list term) (u : term) {struct ts} : comparison :=
    match ts with
    | [] => match u with
            | TInt _ => Gt
            | TList [] => Eq
            | _ => Lt
            end
    | h :: ts' =>
        match u with
        | TInt _ | TAtom _ | TList [] => Gt
        | TList (h' :: us') => thenc (term_compare h h') (list_compare ts' (TList us'))
        | TApp g [b1; b2] =>
            thenc (atom_compare "[|]" g)
                  (thenc (term_compare h b1) (thenc (list_compare ts' b2) Lt))
        | TApp _ bs => Nat.compare 2 (length bs)
        end
    end in
  match t with
  | TInt n => match u with TInt m => Z.compare n m | _ => Lt end
  | TAtom a => match u with
               | TInt _ | TList [] => Gt
               | TAtom b => atom_compare a b
               | _ => Lt
               end
  | TList ts => list_compare ts u
  | TApp f ts =>
      match u with
      | TInt _ | TAtom _ | TList [] => Gt
      | TApp g us =>
          thenc (Nat.compare (length ts) (length us))
                (thenc (atom_compare f g) (args_compare ts us))
      | TList (h' :: us') =>
          match ts with
          | [a1; a2] =>
              thenc (atom_compare f "[|]")
                    (thenc (term_compare a1 h') (thenc (term_compare a2 (TList us')) Gt))
          | _ => Nat.compare (length ts) 2
          end
      end
  end.

(** ## Sorting

    The compiler uses a stable sort to keep equal elements in their
    original order. When it needs a set instead, it removes adjacent
    duplicates from that sorted list. *)

Section Sorting.
  Context {A : Type} (cmp : A -> A -> comparison).

  (** The merges below take one element off one list or both at each
      step, so the two lengths together are steps enough. Each is one
      function over that count, not a function of xs holding another
      of ys, so that its C++ extraction is a loop: a merge of two long
      lists would otherwise be as deep as they are long. *)

  (** `merge` in at most n steps. *)
  Fixpoint merge_steps (n : nat) (xs ys : list A) : list A :=
    match n, xs, ys with
    | _, [], _ => ys
    | _, _, [] => xs
    | O, _, _ => xs
    | S n', x :: xs', y :: ys' =>
        match cmp x y with
        | Gt => y :: merge_steps n' xs ys'
        | _ => x :: merge_steps n' xs' ys
        end
    end.

  (** The sorted lists xs and ys merged; of two equal elements, xs's
      comes first. *)
  Definition merge (xs ys : list A) : list A :=
    merge_steps (length xs + length ys) xs ys.

  (** A merge sort's stack of sorted runs: the run at depth i, if
      there is one, has 2^i elements. *)
  Fixpoint push_run (stack : list (option (list A))) (run : list A)
    : list (option (list A)) :=
    match stack with
    | [] => [Some run]
    | None :: stack' => Some run :: stack'
    | Some run' :: stack' => None :: push_run stack' (merge run' run)
    end.

  (** The runs of a stack merged, the oldest first. *)
  Fixpoint merge_runs (stack : list (option (list A))) : list A :=
    match stack with
    | [] => []
    | None :: stack' => merge_runs stack'
    | Some run :: stack' => merge (merge_runs stack') run
    end.

  (** As `msort(Xs, Sorted)`: xs in the order of cmp, equal elements
      in the order they had (a merge sort, as SWI-Prolog's is). *)
  Definition msort (xs : list A) : list A :=
    merge_runs (fold_left (fun stack x => push_run stack [x]) xs []).

  (** A sorted list with one element of each run of equal ones. *)
  Fixpoint dedup (xs : list A) : list A :=
    match xs with
    | x :: (y :: _) as xs' =>
        match cmp x y with Eq => dedup xs' | _ => x :: dedup xs' end
    | _ => xs
    end.

  (** As `sort(Xs, Sorted)`: xs sorted, without duplicates. Its
      results are ordsets. *)
  Definition sort (xs : list A) : list A := dedup (msort xs).

  (** `ord_union` in at most n steps. *)
  Fixpoint union_steps (n : nat) (xs ys : list A) : list A :=
    match n, xs, ys with
    | _, [], _ => ys
    | _, _, [] => xs
    | O, _, _ => xs
    | S n', x :: xs', y :: ys' =>
        match cmp x y with
        | Lt => x :: union_steps n' xs' ys
        | Eq => x :: union_steps n' xs' ys'
        | Gt => y :: union_steps n' xs ys'
        end
    end.

  (** As `ord_union(Xs, Ys, Zs)`: the union of two ordsets. *)
  Definition ord_union (xs ys : list A) : list A :=
    union_steps (length xs + length ys) xs ys.

  (** `ord_subtract` in at most n steps. *)
  Fixpoint subtract_steps (n : nat) (xs ys : list A) : list A :=
    match n, xs, ys with
    | _, [], _ => []
    | _, _, [] => xs
    | O, _, _ => xs
    | S n', x :: xs', y :: ys' =>
        match cmp x y with
        | Lt => x :: subtract_steps n' xs' ys
        | Eq => subtract_steps n' xs' ys'
        | Gt => subtract_steps n' xs ys'
        end
    end.

  (** As `ord_subtract(Xs, Ys, Zs)`: the elements of the ordset xs
      that are not in the ordset ys. *)
  Definition ord_subtract (xs ys : list A) : list A :=
    subtract_steps (length xs + length ys) xs ys.

  (** `ord_intersection` in at most n steps. *)
  Fixpoint intersection_steps (n : nat) (xs ys : list A) : list A :=
    match n, xs, ys with
    | _, [], _ => []
    | _, _, [] => []
    | O, _, _ => []
    | S n', x :: xs', y :: ys' =>
        match cmp x y with
        | Lt => intersection_steps n' xs' ys
        | Eq => x :: intersection_steps n' xs' ys'
        | Gt => intersection_steps n' xs ys'
        end
    end.

  (** As `ord_intersection(Xs, Ys, Zs)`: the elements of the ordset
      xs that are in the ordset ys too. *)
  Definition ord_intersection (xs ys : list A) : list A :=
    intersection_steps (length xs + length ys) xs ys.

  (** As `ord_memberchk(X, Xs)`: whether x is in the ordset xs. *)
  Fixpoint ord_mem (x : A) (xs : list A) : bool :=
    match xs with
    | [] => false
    | y :: xs' =>
        match cmp x y with
        | Lt => false
        | Eq => true
        | Gt => ord_mem x xs'
        end
    end.
End Sorting.

(** Whether two ordsets of names are the same. *)
Fixpoint names_eqb (xs ys : list name) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => name_eqb x y && names_eqb xs' ys'
  | _, _ => false
  end.

Example order_kinds :
  msort term_compare
    [TApp "g" [TAtom "a"; TAtom "b"]; TList [TAtom "a"]; TAtom "b";
     TApp "-" [TAtom "a"; TAtom "b"]; TList []; TInt 3; TAtom "a"; TInt (-1)]
  = [TInt (-1); TInt 3; TList []; TAtom "a"; TAtom "b";
     TApp "-" [TAtom "a"; TAtom "b"]; TList [TAtom "a"];
     TApp "g" [TAtom "a"; TAtom "b"]].
Proof. reflexivity. Qed.

Example sort_dedups :
  sort Z.compare [3; 1; 2; 3; 1]%Z = [1; 2; 3]%Z.
Proof. reflexivity. Qed.
