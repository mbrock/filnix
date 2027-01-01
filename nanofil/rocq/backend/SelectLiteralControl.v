(** The emitter chooses among three moves for a literal address. We
    check the first instruction and the zero [[lower]] on the selected
    item, including a literal that wraps around to a small address. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Maps Syntax IRNotation Validate.
From Backend Require Import Asm Plan Fuse Abi Regs Layout Amd64Compiled Amd64AuditCompiler SelectDriver.
From Backend Require Encode SelectCursorForm.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition probe k z :=
  let md := [IFunc ir_fn{ "export" "read"() -> (RClass W) {
    @"entry": (Let (TAtom "out") k VaArg [Const z]) => ret #0
  } }] in
  (valid md, match force_pieces (module_code_allocated md) with
    | Some os => match Encode.encode_lines false (output_lines os) with inl _ => true | _ => false end
    | _ => false end,
    flat_map (fun x => if SelectCursorForm.fam_consume x then [firstn 2 (emitted x)] else []) (items md)).

Definition expected op suffix n r := (Some true,true,
  [[ins op suffix [imm n;reg r]; ins "mov" "q" [imm 0;reg "rcx"]]]).

Example encodings :
  [probe W 0; probe P 42; probe L (-1); probe Double 2147483648; probe Single (2^64 + 42)] =
  [expected "mov" "l" 0 "eax"; expected "mov" "l" 42 "eax"; expected "mov" "q" (-1) "rax";
   expected "movabs" "q" 2147483648 "rax"; expected "mov" "l" 42 "eax"].
Proof. vm_compute. reflexivity. Qed.

Example widths :
  [SelectCursorForm.literal_size Extended 16; SelectCursorForm.literal_size Extended 10;
   SelectCursorForm.literal_size P 4; SelectCursorForm.literal_size Single 8] = [true;false;false;false].
Proof. reflexivity. Qed.
