(** The variadic adapter must fit the private frame below the saved
    arguments. We reserve enough space for the largest packet that the
    caller may send, so this check needs only the provider's code.
    We currently refuse named Single and Double parameters and results.
    Lifting that restriction requires proofs for the floating-point
    register bank. Single also needs support in the packet check.
    The current proof requires an empty list of local objects and a
    [[snapshot]] parameter whose name differs from every named argument.
    No top-level theorem uses this provider check yet. *)
From Stdlib Require Import List Bool ZArith.
From Nanofil Require Import Syntax Semantics.
From Backend Require Abi SelectRep PacketRoot SelectNamedTarget Amd64StaticUsesLines.
Import ListNotations.
Local Open Scope Z_scope.

(** Only named parameters need a register of the indicated class.
    The thread buffer carries an extra double as a long word. *)
Definition scalar k := match k with W | L | P => true | _ => false end.
Definition scalar_result r := match r with RVoid => true | RClass k => scalar k | _ => false end.
Definition classes f := forallb (fun p => scalar (fst p)) (fn_params f) && scalar_result (fn_ret f).
From Backend Require Import SelectVariadicDepth.

(** The plan fixes the depth of the private body. A missing plan or
    register allocation gives us no bound, so we refuse the provider. *)
Definition required md f := let sy := Abi.module_symbols md in
  match Abi.lower_function sy f with
  | Some pl => match Amd64StaticUsesLines.allocated_context sy f pl with
    | Some rc => Some (promotion_bound + PacketRoot.drop f + 16 + Z.max 0 (SelectRep.depth rc))
    | None => None end
  | None => None end.

(** The loader checks the private frame once for all callers. *)
Definition eligible md f := variadic_func f &&
  (match local_objects f with [] => true | _ => false end) &&
  SelectNamedTarget.separate f && classes f &&
  match required md f with Some n => n <=? SelectRep.stack_slack | None => false end.
