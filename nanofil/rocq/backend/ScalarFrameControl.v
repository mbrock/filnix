(** The validator and the emitter accept more calls than the scalar
    selector does. We change one feature of the call at a time and
    record which test refuses the resulting instruction. *)
From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Syntax Validate IRNotation.
From Backend Require Import Asm Layout Regs Amd64Compiled Amd64AuditCompiler Amd64Labels
  SelectDriver SelectFamilies SelectInvoke SelectImportLane.
From Backend Require SelectDirectPacket.
Import ListNotations.
Local Open Scope string_scope.

Definition sample tail k := [
  IFunc ir_fn{ "export" "caller"() -> (RClass W) {
    @"start": code(Call (CResult (TAtom "r") W) (Global (TAtom "f")) [] :: tail) => ret %"r" } };
  IFunc ir_fn{ "local" "f"() -> (RClass k) { @"start": => ret #17 } }].

Definition mixed := [
  IFunc ir_fn{ "export" "caller"(Double %"d") -> (RClass W) {
    @"start": call %"r":W = $"f"(Double %"d", L #1, L #2, L #3, L #4, L #5) => ret %"r" } };
  IFunc ir_fn{ "local" "f"(Double %"d", L %"a", L %"b", L %"c", L %"e", L %"g") -> (RClass W) {
    @"start": => ret #17 } }].

Definition inspect md :=
  (Validate.valid md, match force_pieces (module_code_allocated md) with
  | Some os => unique_labels (output_lines os) | None => false end,
  flat_map (fun x => match action x with
  | Instruction n eb off op => match decode_scalar op, nth_error (fn_blocks (fn x)) n with
    | Some (_,d,name,sig,args),Some b =>
      let rc := context x in let private := private_callee rc name in
      let target := if private then private_label (name_text name) else impl_symbol sig (name_text name) in
      [(fam_call_for true md x, no_local_objects (fn x) || done_call b eb off,
        local_destination x d, forallb (mixed_argument x) args,
        SelectDirectPacket.supports private (Abi.fast_args args),
        source_ok (SelectDirect.call_suffix b eb off) (binding_of rc d) name args,
        scalar_target md private target name args (type_of rc d))]
    | _,_ => [] end
  | _ => [] end) (items md)).

(** Each row reports validation, emission with unique labels, and the
    calls that decoded. The first bit of a call is the family decision.
    The next six follow the tests in [ScalarFrame.residual]. *)
Example restrictions : map inspect [sample [] W; sample [Loc (TAtom "sample.c") 3] W;
  sample [LocalAlloc (TAtom "buf") 8] W; sample [] L; mixed] =
  [(Some true,true,[(true,true,true,true,true,true,true)]);
   (Some true,true,[(false,true,true,true,true,false,true)]);
   (Some true,true,[(false,false,true,true,true,true,true)]);
   (Some true,true,[(false,true,true,true,true,true,false)]);
   (Some true,true,[(false,true,true,true,false,true,true)])].
Proof. vm_compute. reflexivity. Qed.
