(** Each function changes one input to the cursor check. We test the
    emitted items as well as validation and encoding, so an omitted
    cursor instruction cannot pass as a rejected one. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax IRNotation Validate.
From Backend Require Import Asm Plan Fuse Abi Regs Layout EmitOps Amd64Compiled Amd64AuditCompiler SelectDriver SelectFamilies.
From Backend Require Encode SelectInvoke.
Import ListNotations.
Local Open Scope string_scope.

Definition sample k v := [IFunc ir_fn{ "export" "read"(P %"p") -> (RClass W) {
  @"entry": (Let (TAtom "out") k VaArg [v]) => ret #0
} }].
Definition local_case v := [IFunc ir_fn{ "export" "read"(P %"p") -> (RClass W) {
  @"entry": alloca "cell" 8; (Let (TAtom "out") W VaArg [v]) => ret #0
} }].
Definition probe md := (valid md, match force_pieces (module_code_allocated md) with
  | Some os => match Encode.encode_lines false (output_lines os) with inl _ => true | _ => false end
  | _ => false end, forallb (fun x => match action x with
  | Instruction _ _ _ (EPlain _ (PAbi [AOrigin; AConsumeVa _ _ _ _])) => true
  | _ => family_with true true md x end) (items md),
  flat_map (fun x => match action x with
  | Instruction _ _ _ (EPlain _ (PAbi [AOrigin; AConsumeVa k v sz _])) =>
      [(v,k,sz,SelectInvoke.no_local_objects (fn x),family_with true true md x)]
  | _ => [] end) (items md)).
Definition p := Tmp (TAtom "p").
Example independent : map probe [sample W p; sample W (Const 0); sample W (Const 42);
    sample Single (Const 42); sample Single p; local_case (Const 42); local_case p] =
  [(Some true,true,true,[(p,W,4%Z,true,true)]);
   (Some true,true,true,[(Const 0,W,4%Z,true,true)]);
   (Some true,true,true,[(Const 42,W,4%Z,true,true)]);
   (Some true,true,true,[(Const 42,Single,4%Z,true,true)]);
   (Some true,true,true,[(p,Single,4%Z,true,false)]);
   (Some true,true,true,[(Const 42,W,4%Z,false,true)]);
   (Some true,true,true,[(p,W,4%Z,false,false)])].
Proof. vm_compute. reflexivity. Qed.
