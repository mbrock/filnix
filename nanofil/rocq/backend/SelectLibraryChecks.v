(** Each library call can take two paths. We check that the compiler
    emitted the instructions for both paths in the same file. We also
    check that doubles can take the generic path while single precision
    arguments and floating-point results still need a fast entry. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax IRNotation.
From Backend Require Import Plan Regs Amd64Compiled SelectDriver SelectInvoke SelectImportLane SelectFamilies.
From Backend Require Import SelectLibrary SelectLibrarySpan SelectLibraryExample.
Import ListNotations.

Definition inspect program os x := match action x with
  | Instruction _ _ _ op => match decode_named (unmark op) with
    | Some (_,d,TEntry name (SigNumber sig),args) =>
        [(fam_outside program x, generic_capable (binding_of (context x) d) args,
          SelectLibrarySpan.check os program name sig args (context x) d)]
    | _ => [] end
  | _ => [] end.
Example three : match force_pieces (module_code_allocated md) with
  | Some os => flat_map (inspect md os) (items md) = repeat (true,true,true) 3
  | None => False end.
Proof. vm_compute. reflexivity. Qed.

(** This caller isolates the first call to fprintf in GNU Hello's
    main function. The first two pointers fill the fixed parameters.
    The third supplies the argument for the format string. *)
Local Open Scope string_scope.
Definition hello := [IFunc ir_fn{ "export" "main"(P %"iw_1.v41", P %"iw_1.iw_1.v5", P %"iw_1.iw_1.v7") -> (RClass W) {
  @"entry": call %"iw_1.iw_1.v8" : W = $"fprintf"(P %"iw_1.v41", P %"iw_1.iw_1.v5", P %"iw_1.iw_1.v7") => ret %"iw_1.iw_1.v8"
} }].
Example hello_fprintf : match force_pieces (module_code_allocated hello) with
  | Some os => flat_map (inspect hello os) (items hello) = [(true,true,true)]
  | None => False end.
Proof. vm_compute. reflexivity. Qed.
Example double_site : match force_pieces (module_code_allocated double_caller) with
  | Some os => flat_map (inspect double_caller os) (items double_caller) = [(true,true,true)]
  | None => False end.
Proof. vm_compute. reflexivity. Qed.
Example skip_single : generic_capable CVoid [Arg Single (Const 0)] = false.
Proof. reflexivity. Qed.
Example take_double : generic_capable CVoid [Arg Double (Const 0)] = true.
Proof. reflexivity. Qed.
Example skip_double_result : generic_capable (CResult (TAtom "r") Double) [Arg L (Const 0)] = false.
Proof. reflexivity. Qed.
Example skip_marker : generic_capable CVoid (repeat (Arg L (Const 0)) 17) = false.
Proof. reflexivity. Qed.
