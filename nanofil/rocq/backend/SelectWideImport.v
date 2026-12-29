(** The caller sends six integers to a function in another file.
    The function reads the last two words from the stack. We follow
    the thunk back to the caller and check the result and stack pointer. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics IRNotation.
From Backend Require Import Asm Layout Regs Amd64Compiled Amd64Word Amd64Memory
  Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditCompiler SelectRep.
From Nanofil Require Validate.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition program := [IFunc ir_fn{ "export" "outer"() -> (RClass L) {
  @"entry": call %"q" : L = $"inner"(W #1, L #2, W #3, L #4, W #17, L #39) => ret %"q"
} }].
Definition code := Eval vm_compute in match force_pieces (module_code_allocated program) with
  | Some os => output_lines os | None => [] end.
Example compiled : Validate.valid program = Some true /\
  exists os, force_pieces (module_code_allocated program) = Some os.
Proof. split; [reflexivity|eexists; vm_compute; reflexivity]. Qed.

(** The getter returns a function object at 512. Its fast entry calls
    an external helper at 1024. The helper sees the stack pointer
    before the call pushes its return address. *)
Definition symbol := impl_symbol 23561750 "inner".
Definition helper name u :=
  if String.eqb name (getter_symbol "inner") then Some (set_reg S64 RAX 512 (set_reg S64 RDX 512 u))
  else if String.eqb name symbol then
    let x := read_at S64 (bytes u) (stack u) in
    let y := read_at S64 (bytes u) (stack u + 8) in
    Some (set_reg S64 RAX 0 (set_reg S64 RDX (y - x) u))
  else None.
Definition rt := mkLinkage (fun name => match label_pc code name with
  | Some pc => Some (Z.of_nat pc) | None => if String.eqb name symbol then Some 1024 else None end)
  helper no_stops.
Definition link : addresses rt code.
Proof.
  refine (Build_addresses rt code Z.of_nat (fun x =>
    if (0 <=? x) && Nat.ltb (Z.to_nat x) (List.length code) then Some (Z.to_nat x) else None)
    _ _ (fun x => if x =? 1024 then Some symbol else None) _ _).
  - intros pc Bound. vm_compute in Bound. change (0 <= Z.of_nat pc < 18446744073709551616). lia.
  - intros x pc. destruct (_ && _) eqn:Test.
    + rewrite andb_true_iff, Z.leb_le, Nat.ltb_lt in Test. split; [intros [= <-]|intros [_ <-]]; f_equal; lia.
    + rewrite andb_false_iff, Z.leb_gt, Nat.ltb_ge in Test. split; [discriminate|intros [Bound <-]; lia].
  - intros x name. destruct (x =? 1024) eqn:Eq; [|discriminate]. apply Z.eqb_eq in Eq. subst x.
    intros [= <-]. split; reflexivity.
  - intros name pc At. cbn [rt symbol_address]. now rewrite At.
Defined.

Definition input := mkMachine (fun r => match r with RSP => 4096 | RBP => 4128 | _ => 0 end)
  (fun _ => false) (write_at S64 (write_at S64 (write_at S64 (fun _ => 0) 504
    (EmitInst.function_bits + 512)) 512 1024) 528 23561750) (fun _ => true).

Fixpoint run fuel pc u := match fuel with
  | O => (pc,stack u,get_reg S64 R10 u)
  | S n => match nth_error code pc with
    | Some line => match file_step link (fun _ => false) pc line u with
      | Some (Go next,v) => run n next v
      | _ => (pc,stack u,0) end
    | None => (pc,stack u,0) end end.

Example transfer : run 71 18 input = (34%nat,4096,22).
Proof. vm_compute. reflexivity. Qed.

From Backend Require Import SelectImportPacket.

(** The fast signature has its own smaller limit. We test the room
    check alone so that the signature cannot hide a missing bound. *)
Example room_boundary :
  import_room (repeat (Arg L (Const 1)) 1365) = true /\
  import_room (repeat (Arg L (Const 1)) 1366) = false.
Proof. vm_compute. now split. Qed.
