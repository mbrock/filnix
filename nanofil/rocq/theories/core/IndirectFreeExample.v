(** A caller receives the address of `c: free` and a pointer to release.
    The global table gives the function its address, but the module
    supplies no body. The [[runtime]] must therefore decide whether
    the pointer is safe to release. *)

From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics Run Validate IRNotation.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Module D := Driver InterpRuntime.

Definition caller := ir_fn{ "export" "caller"(P %"fp", P %"x") -> RVoid {
  @"entry": %"q" : F = CheckFunction %"fp"; rawcall void %"q"(P %"x") => ret void
} }.
Definition md := [IFunc caller].
Definition fp := mkPtr 4096 (Fn free_name).
Definition ge := mkGenv md [(free_name, fp)] free_res.

(** Both calls pass the same function check. Neither argument carries
    a [[capability]], so only the null pointer may pass. *)
Definition trial a :=
  match call_frame caller [WPtr fp; WPtr (mkPtr a CNone)] with
  | Some fr => D.run_steps ge 8%positive (mkConfig fr [] empty_mem (-1), InterpRuntime.start)
  | None => inr (Halted "call")
  end.

Example validated_caller : valid md = Some true /\ module_checked md = true.
Proof. vm_compute. split; reflexivity. Qed.

Example null_returns : trial 0 = inr (Finished RetVoid).
Proof. vm_compute. reflexivity. Qed.

Example nonzero_traps : trial 1 = inr (Finished (Trap InvalidFree)).
Proof. vm_compute. reflexivity. Qed.
