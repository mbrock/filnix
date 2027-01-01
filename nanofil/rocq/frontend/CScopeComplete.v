(** The C lowerer saves the variadic argument cursor and the caller's
    return destination in the function scope. Even a statement that
    evaluates a builtin or inline assembly preserves both operands.
    We can therefore check them once when we enter the function. *)
From Frontend Require Import CScopeRun.
From Frontend Require CScopeMemory CScopeArithmetic CScopeCalls CScopeHelpers CScopeBuiltins CScopeAsm.

Lemma helpers : Helpers.
Proof.
  exact (Build_Helpers CScopeMemory.abi CScopeMemory.arm CScopeHelpers.assign
    CScopeCalls.atomic CScopeCalls.atomic_load CScopeHelpers.binary CScopeCalls.call
    CScopeHelpers.converted CScopeHelpers.convert CScopeMemory.copy CScopeHelpers.complex
    CScopeCalls.decay CScopeArithmetic.size CScopeCalls.ident CScopeCalls.join
    CScopeMemory.load CScopeMemory.words CScopeCalls.member CScopeHelpers.loaded
    CScopeHelpers.read_place CScopeHelpers.write_place CScopeHelpers.pointer
    CScopeCalls.returned CScopeHelpers.modify CScopeCalls.aligned CScopeMemory.store
    CScopeArithmetic.truth CScopeHelpers.unary CScopeHelpers.slot CScopeMemory.zero
    CScopeCalls.zero_return).
Qed.

(** The callbacks that evaluate operands obey the same rule as the
    enclosing expression. The extension proofs use it for each input
    and output in turn. *)
Lemma extensions : Extensions.
Proof.
  exact (Build_Extensions (CScopeBuiltins.keeps_lower_builtin helpers)
    (CScopeBuiltins.keeps_generic_vector_convert helpers)
    (fun cb a => CScopeAsm.asm cb a (read_place helpers) (convert helpers)
      (binary helpers) (write_place helpers))
    (fun cb a => CScopeAsm.empty_asm cb a (store helpers))).
Qed.

Theorem frame fuel : Frame fuel.
Proof. exact (CScopeRun.frame helpers extensions fuel). Qed.
