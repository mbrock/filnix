(** The two addresses in [pass_pp] have different sources. Replacing
    only the first [[lower]] with the second keeps the size and all
    four word classes intact. The decoder must still reject the row. *)
From Stdlib Require Import List.
From Nanofil Require Import Syntax Validate.
From Backend Require Import Plan Regs SelectDriver SelectBufferItems.
From Backend Require SelectBufferRun.
Import ListNotations.

Example pair : valid SelectBufferRun.md = Some true /\
  map accepts (items SelectBufferRun.md) = [false;true].
Proof. vm_compute. now split. Qed.

Example wrong_lower : match items SelectBufferRun.md with
  | [_;x] => match action x with
    | Terminator _ eb => match eb_jump eb with
      | EJumpPlain (PReturnBuffer [a;_;b;lo]) => row x [a;lo;b;lo] = false
      | _ => False end
    | _ => False end
  | _ => False end.
Proof. vm_compute. reflexivity. Qed.
