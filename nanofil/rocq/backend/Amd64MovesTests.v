(** The checker can distinguish a bad displacement from
    an unencodable one. It can also reject a change
    inside the span when the rows still describe the
    old address. We use the same proposed rows to show
    what a safety certificate can leave unspecified. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout Regs Amd64AuditExamples
  Amd64WordMoves Amd64MovesExact Amd64EmitValidate Amd64PatchEntry Amd64EmitReuse.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Example moves_boundaries :
  move_trial 16 0 1 slide = Some true /\
  move_trial 15 0 1 slide = Some false /\
  move_trial 8 0 0 [Move Read 0; Move Read 0; Move Write 0] = Some true /\
  move_trial 2147483647 2147483639 0 [] = Some true /\
  move_trial 2147483647 0 2147483640 [] = Some false.
Proof. vm_compute. repeat split. Qed.

Example refused_moves :
  move_trial 8 0 (-1) [] = Some false /\
  move_trial 8 (-2147483648) 0 [] = Some false /\
  move_trial 8 (-2147483649) 0 [] = None /\
  move_trial 8 0 2147483648 [] = None /\
  move_trial 2147483648 0 0 [] = None.
Proof. vm_compute. repeat split. Qed.

Definition move_edit pc replacement :=
  let md := move_module 16 0 1 slide in
  let f := move_function 16 0 1 slide in
  option_map (fun out =>
    check_explanation (module_symbols md) f
      (Explained (at_line (listing out) pc replacement) (proposed out)))
    (move_output 16 0 1 slide).

Example changed_addresses :
  move_edit 22 (ins0 "jae" [sym (patch_failure 16)]) = Some false /\
  move_edit 27 (address_line HR10 1) = Some false /\
  move_edit 27 (address_line HR11 0) = Some false /\
  move_edit 29 (address_line HR10 9) = Some false /\
  move_trial 16 1 1 slide = Some true.
Proof. vm_compute. repeat split. Qed.

(** Both edits below keep the same address.
    Replacing a load by a store changes the behavior
    even though the guard grants permission to write.
    Loading into the pointer register instead would
    break the next address calculation. *)

Example changed_operands :
  move_edit 28 (data_line Write HR11) = Some true /\
  move_edit 28 (data_line Read HR10) = Some false /\
  move_edit 30 (data_line Read HR11) = Some true.
Proof. vm_compute. repeat split. Qed.
