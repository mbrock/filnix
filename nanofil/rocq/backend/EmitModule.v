(** # The lines of a module

    As filc_amd64.pl's `module_emit/4` with every temporary in its
    stack slot: the lines of each item in order, then those of each
    weak thunk, then the end of the file. The gate (emit.sh) holds
    each list to the Prolog compiler's. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax Maps.
From Backend Require Import Text Asm Plan Abi Layout Emit EmitData EmitThunk.
Import ListNotations.
Local Open Scope list_scope.

(** The lines of an item, a function's with selected branches or
    not. A function that calls setjmp keeps the reference selection,
    as `placed_lines/7` keeps it. Nothing for a function the model
    keeps outside the core subset, or one the backend builds no plan
    for. *)
Definition item_code (selected : bool) (sy : symbols) (it : item) : option (list line) :=
  match it with
  | IFunc f =>
      option_map (function_code (selected && negb (setjmp_func f))) (lower_function sy f)
  | IOutside _ _ => None
  | IData n lk align items => Some (data_lines n lk align items)
  | IAlias n lk target => Some (alias_lines sy n lk target)
  end.

(** The end of the file: the stack is not executable. *)
Definition end_lines : list line := [Dir (DSection SNoteGnuStack)].

(** The last piece of every module. It stands alone, with its type
    written out, because a C++ extraction cannot type a `Some`
    inside a function that is an element of a list. *)
Definition end_piece (_ : unit) : option (list (list line)) := Some [end_lines].

(** A module's lists of lines, a piece at a time, in the order
    `module_emit/4` gives them: a piece for each item, one for all
    the weak thunks and one for the end of the file. A driver asks
    for a piece, prints its lists and drops them before it asks for
    the next, so the lines of a whole module are never all alive.
    A piece is nothing if its item or a thunk has no lines. *)
Definition module_code (selected : bool) (md : module)
  : list (unit -> option (list (list line))) :=
  let sy := module_symbols md in
  map (fun it _ => option_map (fun ls => [ls]) (item_code selected sy it)) md
  ++ [fun _ => option_map (map thunk_lines) (lower_thunks sy md);
      end_piece].

(** The reference: no branch is selected. *)
Definition item_lines : symbols -> item -> option (list line) := item_code false.
Definition module_pieces : module -> list (unit -> option (list (list line))) :=
  module_code false.

(** The lists of lines of a module: every piece's. Nothing if some
    piece is nothing. *)
Definition module_lines (md : module) : option (list (list line)) :=
  option_map (@concat _) (all_some (fun piece => piece tt) (module_pieces md)).
