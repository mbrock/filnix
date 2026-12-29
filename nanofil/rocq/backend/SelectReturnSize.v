(** An indirect caller expects a word from a function declared to
    return nothing. The IR stops before the function can run its
    first instruction. The [[fast-generic-convention|generic entry]]
    in the emitted code calls the function first. *)

From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics Validate IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition caller := ir_fn{ "export" "caller"(P %"p") -> (RClass W) {
  @"entry": %"q" : F = CheckFunction %"p";
    rawcall %"r" : W = %"q" () => ret %"r"
} }.
Definition callee := ir_fn{ "export" "callee"() -> RVoid {
  @"entry": => unreachable
} }.
Definition program := [IFunc caller; IFunc callee].
Definition target := mkPtr 4096 (Fn (TAtom "callee")).
Definition ge := mkGenv program [(TAtom "callee",target)] free_res.

(** The pointer check succeeds. The next step reports a short return
    instead of entering the block that would stop at [Unreachable]. *)
Example short_return_before_entry m :
  valid program = Some true /\ exists fr start checked,
    call_frame caller [WPtr target] = Some fr /\
    step ge (mkConfig fr [] m (-1)) = Next start /\
    step ge start = Next checked /\
    step ge checked = Done (Trap ReturnSize).
Proof. split; [vm_compute; reflexivity|]. do 3 eexists. repeat split; reflexivity. Qed.
