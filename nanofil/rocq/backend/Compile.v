(** # From an unchecked module to its lines

    As main.pl's `compile` command for a Fil-C module, without -O:
    the module is pizlonated (Pizlonate.v), read as the model's
    syntax (Transport.v), judged by the model's
    [[validator]] (Validate.v), and its lines are those of
    EmitModule.v. Nothing of Prolog is in the path; the gate
    (tests/compile.sh) holds the printed lines to those of
    `nanofil compile`.

    Two things the Prolog compiler does are not done here, so it
    refuses some modules that [compile] takes:

    - It runs `valid_module/1` on the module as written, before
      pizlonation. Here only the checked module is judged.
    - It checks the `context/2` items (provenance's records), which
      pizlonation drops here.

    The lines of a module both take are the same.

    [compile_promoted] is main.pl's `compile-promoted` command:
    before pizlonation the module is promoted (Promote.v) and its
    copies are propagated (Copy.v), and the emission selects its
    branches (Emit.v). The same gate, with COMMAND=compile-promoted,
    holds its lines to those of `nanofil compile-promoted`. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax Validate ValidFast Transport.
From Backend Require Import Text Asm Pizlonate Copy Promote EmitModule Regs Checks FreshChecks.
Import ListNotations.
Local Open Scope string_scope.

(** What becomes of a module. *)
Inductive compiled :=
| Refused (why : string)
    (** Not a valid module: the Prolog compiler refuses it too. *)
| Outside (why : string)
    (** A module this compiler does not take, though it may be
        valid. *)
| Pieces (ps : list (unit -> option (list (list line)))).
    (** Its lines, a piece at a time ([module_pieces]). A piece is
        nothing for a function the backend builds no plan for. *)

(** Whether the item is not a function, or is one named by an atom.
    ir.pl's validator takes any term as a name, and the Prolog
    emission throws at a function whose name is not an atom, since
    the name is also a string of the function's origin. *)
Definition func_named_by_atom (it : term) : bool :=
  match it with
  | TApp f [name; _; _; _; _] =>
      negb (String.eqb f "func") || match name with TAtom _ => true | _ => false end
  | _ => true
  end.

(** The combined passes preserve validity when each [[raw-access|raw access]]
    still has its own check and the input contains no checks introduced
    by optimization. The compiler tests these conditions on the module
    that the [[validator]] has just accepted. *)
Definition can_skip_recheck (mode : checks_mode) (md : module) : bool :=
  match mode with
  | CMCombined => fresh_checks_module md && unstaged_checks_module md
  | _ => false
  end.

(** The compiler validates the result of [[pizlonate|pizlonation]] before
    running any check passes. If a function lies outside the
    [[core-subset|core subset]], the validator declines the whole module. When [recheck]
    is true, the compiler also validates every rewritten module, even if
    the passes are known to preserve validity. *)
Definition checked_code_with (recheck : bool) (mode : checks_mode)
    (code : module -> list (unit -> option (list (list line)))) (m : term) : compiled :=
  match pizlonate_module m with
  | None => Refused "an item is not of the unchecked grammar"
  | Some checked =>
      match decode_module checked with
      | None => Refused "the checked module does not read back"
      | Some md =>
          match valid_fast md with
          | None => Outside "a function is outside the subset"
          | Some false => Refused "the checked module is not valid"
          | Some true =>
              match mode with
              | CMReference => Pieces (code md)
              | _ =>
                  let md' := checks_module mode md in
                  if negb recheck && can_skip_recheck mode md then Pieces (code md')
                  else
                    match valid_fast md' with
                    | Some true => Pieces (code md')
                    | _ => Refused "the check passes made the module invalid"
                    end
              end
          end
      end
  end.

(** The compiler skips the second validation only when [can_skip_recheck]
    succeeds. The theorem [checked_code_eq] in [ChecksProof](ChecksProof.v)
    proves that the decision preserves both the output and any diagnostic. *)
Definition checked_code (mode : checks_mode)
    (code : module -> list (unit -> option (list (list line)))) (m : term) : compiled :=
  checked_code_with false mode code m.

(** The lines of the unchecked Fil-C module m, its branches selected
    or not, with a check before every access. *)
Definition checked_lines (selected : bool) (m : term) : compiled :=
  checked_code CMReference (module_code selected) m.

(** The same, with the check passes that mode selects. *)
Definition checked_lines_checks (mode : checks_mode) (selected : bool) (m : term) : compiled :=
  checked_code mode (module_code selected) m.

(** The pieces that code gives the module m promoted (Promote.v), its
    copies propagated (Copy.v), pizlonated and checked as mode selects. *)
Definition promoted_code (mode : checks_mode)
    (code : module -> list (unit -> option (list (list line)))) (m : term) : compiled :=
  match promote_module m with
  | None => Refused "promotion refuses the module"
  | Some m1 =>
      match copy_module m1 with
      | None => Refused "copy propagation refuses the module"
      | Some m2 => checked_code mode code m2
      end
  end.

(** As main.pl's `cc` without -O: a module lowered from C is always a
    Fil-C module, even one with no pointer and no call, such as an
    empty translation unit, so no module is plain here. Promoted
    selects promotion and selected branches. *)
Definition cc_checks (mode : checks_mode) (promoted : bool) (m : term) : compiled :=
  if promoted then promoted_code mode (module_code true) m
  else checked_code mode (module_code false) m.

(** As [cc_checks], with register allocation (Regs.v). *)
Definition cc_allocated_checks (mode : checks_mode) (m : term) : compiled :=
  promoted_code mode module_code_allocated m.

(** The backend handles only Fil-C modules. The compiler looks for
    pointers in the original module because promotion can remove every
    pointer. When [promoted] is true, the compiler promotes locals,
    propagates copies and selects branches. *)
Definition compile_checks (mode : checks_mode) (promoted : bool) (m : term) : compiled :=
  match m with
  | TApp f [TList items] =>
      if negb (String.eqb f "module") then Refused "not a module"
      else if negb (forallb func_named_by_atom items) then
        Refused "a function's name is not an atom"
      else if negb (module_filc items) then Outside "a plain module"
      else cc_checks mode promoted m
  | _ => Refused "not a module"
  end.

(** The reference checks: a check before every access. *)
Definition compile_as : bool -> term -> compiled := compile_checks CMReference.

(** As `nanofil compile` without -O. *)
Definition compile : term -> compiled := compile_as false.

(** With promotion, copy propagation and selected branches. *)
Definition compile_promoted : term -> compiled := compile_as true.

(** The lines of an unchecked Fil-C module compiled with whole-function
    register allocation and direct register selection (Regs.v). *)
Definition checked_lines_allocated (m : term) : compiled :=
  checked_code CMReference module_code_allocated m.

(** The same, with the check passes that mode selects. *)
Definition checked_lines_allocated_checks (mode : checks_mode) (m : term) : compiled :=
  checked_code mode module_code_allocated m.

(** With promotion, copy propagation, selected branches and register
    allocation (`nanofil-backend compile-allocated`). *)
Definition compile_allocated_checks (mode : checks_mode) (m : term) : compiled :=
  match m with
  | TApp f [TList items] =>
      if negb (String.eqb f "module") then Refused "not a module"
      else if negb (forallb func_named_by_atom items) then
        Refused "a function's name is not an atom"
      else if negb (module_filc items) then Outside "a plain module"
      else cc_allocated_checks mode m
  | _ => Refused "not a module"
  end.

Definition compile_allocated : term -> compiled := compile_allocated_checks CMReference.

(** A module of one function that returns its argument is taken, and
    one with no pointer and no outside call is plain. *)
Example compile_identity :
  match compile (TApp "module" [TList [TApp "func" [TAtom "f"; TAtom "export"; TAtom "p";
           TList [TApp "param" [TAtom "p"; TApp "tmp" [TAtom "a"]]];
           TList [TApp "block" [TAtom "top"; TList []; TList [];
                                TApp "ret" [TApp "tmp" [TAtom "a"]]]]]]]) with
  | Pieces ps => Some (length ps)
  | _ => None
  end = Some 3%nat.
Proof. reflexivity. Qed.

Example compile_plain :
  compile (TApp "module" [TList [TApp "func" [TAtom "f"; TAtom "export"; TAtom "w";
           TList [TApp "param" [TAtom "w"; TApp "tmp" [TAtom "a"]]];
           TList [TApp "block" [TAtom "top"; TList []; TList [];
                                TApp "ret" [TApp "tmp" [TAtom "a"]]]]]]])
  = Outside "a plain module".
Proof. reflexivity. Qed.

(** A use with no definition is refused. *)
Example compile_undefined :
  compile (TApp "module" [TList [TApp "func" [TAtom "f"; TAtom "export"; TAtom "p";
           TList [TApp "param" [TAtom "p"; TApp "tmp" [TAtom "a"]]];
           TList [TApp "block" [TAtom "top"; TList []; TList [];
                                TApp "ret" [TApp "tmp" [TAtom "b"]]]]]]])
  = Refused "the checked module is not valid".
Proof. reflexivity. Qed.

(** A function named by a term that is not an atom is refused. *)
Example compile_name :
  compile (TApp "module" [TList [TApp "func" [TApp "tmp" [TAtom "a"]; TAtom "export"; TAtom "p";
           TList [TApp "param" [TAtom "p"; TApp "tmp" [TAtom "a"]]];
           TList [TApp "block" [TAtom "top"; TList []; TList [];
                                TApp "ret" [TApp "tmp" [TAtom "a"]]]]]]])
  = Refused "a function's name is not an atom".
Proof. reflexivity. Qed.
