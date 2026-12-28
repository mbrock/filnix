(** A variable shift reads its count from the low byte of RCX. The
    emitter uses this form even when the count and the shifted value
    come from the same argument. The file machine masks the count
    to five bits before shifting the 32-bit destination. *)

From Stdlib Require Import List String ZArith Arith.
From Nanofil Require Import Syntax.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Plan Layout Regs LocatedAllocation Amd64File
  Amd64Word Amd64Machine Amd64Step Amd64Survives Amd64StaticUsesLines.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Module Shift.
Import IRNotation.
Definition self := ir_fn{ "export" "self"(W %"x") -> (RClass W) {
  @"entry": %"d" : W = Shl %"x", %"x" => ret %"d"
} }.
Definition instruction := ir{ %"d" : W = Shl %"x", %"x" }.
End Shift.

Definition shift_lines := [ins "mov" "l" [reg "r10d"; reg "ecx"];
                           ins "shl" "l" [reg "cl"; reg "r10d"]].

Example allocated_shift :
  let md := [IFunc Shift.self] in let sy := Abi.module_symbols md in
  Validate.valid md = Some true /\ plain_function Shift.self = true /\
  match Abi.lower_function sy Shift.self with
  | Some pl => match allocated_context sy Shift.self pl, allocated_blocks pl with
    | Some rc, [eb] => eb_insts eb = [EPlain 0 (PInst (FPlain Shift.instruction))] /\
      reinst_lines rc (eb_label eb) (EPlain 0 (PInst (FPlain Shift.instruction))) = shift_lines
    | _, _ => False end
  | None => False end.
Proof. vm_compute. repeat split. Qed.

Example decode_shift_line code :
  file_decode code (nth 1 shift_lines (ins0 "ud2" [])) = Some (Extra (ShiftCL ShiftLeft true R10)).
Proof. reflexivity. Qed.

Example step_shift_line {rt code} (addrs : addresses rt code) h pc s :
  let count := get_reg S8 RCX s mod 32 in
  let x := get_reg S32 R10 s in
  let v := wrap S32 (Z.shiftl x count) in
  file_step addrs h pc (nth 1 shift_lines (ins0 "ud2" [])) s =
    Some (Go (S pc), set_flags h (shift_flags true S32 x count v) (set_reg S32 R10 v s)).
Proof. reflexivity. Qed.
