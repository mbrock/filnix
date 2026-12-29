(** One function chooses between two pointers. The other swaps
    them each time it goes around a loop. In both cases, the
    processor must copy the [[lower]] of the pointer that each
    [[phi]] selects, as well as its address. *)

From Stdlib Require Import List Bool String ZArith.
From Nanofil Require Import Term Syntax Values Semantics Dominance.
From Nanofil Require IRNotation.
From Backend Require Import Asm Plan Layout Emit Regs Fuse Amd64AuditCompiler Amd64StaticUsesLines
  Amd64Compiled Located LocatedAllocation Gimso SelectDriver SelectPhiMoves.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Module MoveExamples.
Import IRNotation.

Definition donor := [IFunc ir_fn{ "export" "choose"(W %"flag", P %"x", P %"y") -> (RClass P) {
  @"start": => br %"flag" ? "yes" : "no";
  @"yes": => goto "join";
  @"no": => goto "join";
  @"join" [%"z" : P = phi("yes" => %"x", "no" => %"y")]: => ret %"z"
} }].

Definition swap := [IFunc ir_fn{ "export" "swap"(P %"a", P %"b") -> RVoid {
  @"entry": => goto "loop";
  @"loop" [%"x" : P = phi("entry" => %"a", "loop" => %"y");
           %"y" : P = phi("entry" => %"b", "loop" => %"x")]: => goto poll "loop"
} }].
End MoveExamples.

Definition new_edge md from dst src result cycle := match items md with
  | x :: _ => let pm := allocated_placement (fn x) (lowered x) (context x) in
    let lines := redge_moves (context x) (TAtom from) (To (TAtom dst)) "j" in
    match find_block (TAtom dst) (fn_blocks (fn x)) with
    | Some b => match pm_lower pm (TAtom src), pm_lower pm (TAtom result) with
        | HSlot d,HSlot e => negb (Z.eqb d e) | _,_ => false end &&
        Bool.eqb cycle (existsb (fun ln => match ln with Ins _ _ [_;OReg "rcx"] => true | _ => false end) lines) &&
        negb (literal_edge pm (TAtom from) (b_phis b) lines) &&
        edge_ok pm (context x) (TAtom from) (b_phis b) lines &&
        negb (edge_ok pm (context x) (TAtom from) (b_phis b) (tl lines))
    | _ => false end
  | _ => false end.

(** The old check accepted only constants. Both functions copy
    pointers that the caller supplied. We also check that removing
    the first instruction makes the new check reject each copy. *)
Example compiled_moves : validated MoveExamples.donor /\ validated MoveExamples.swap /\
  match force_pieces (module_code_allocated MoveExamples.donor), force_pieces (module_code_allocated MoveExamples.swap) with
  | Some _,Some _ => new_edge MoveExamples.donor "no" "join" "y" "z" false = true /\
                     new_edge MoveExamples.swap "loop" "loop" "x" "y" true = true
  | _,_ => False end.
Proof. vm_compute. repeat split. Qed.
