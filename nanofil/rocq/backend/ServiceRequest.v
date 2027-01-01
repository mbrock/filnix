(** The caller prepares its frame before the helper chooses a result.
    The request fixes the registered address, the continuation and the
    arguments. Only the reply supplies an outcome and an output memory. *)
From Stdlib Require Import List ZArith.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Located.
From Backend Require OpaqueService.

Record request := Ask {
  base : Z; operand : name; label : name; dest : call_result; args : list arg;
  rest : list inst; branch : jump; actual : list word
}.

Definition reply q o m := OpaqueService.ReturnAt (base q) (operand q) (label q)
  (dest q) (args q) (rest q) (branch q) (actual q) o m.
Definition code q := RawCall (dest q) (Tmp (operand q)) (args q).
Definition source q := Exec (label q) (code q :: rest q) (branch q).
Definition continuation l q := mkCallSite (label q) (dest q) (fn_name (lf_fn (lc_frame l)))
  (args q) (rest q) (branch q).

Definition at_lower ge ir q := let fr := c_frame ir in
  fr_doomed fr = None /\ fr_at fr = source q /\
  value_x ge (fr_env fr) F (Tmp (operand q)) = Some (WPtr (OpaqueService.pointer (base q))) /\
  function_check_res ge (OpaqueService.pointer (base q)) = Some ok.
Definition evaluated ge ir q :=
  map_option (arg_x ge (fr_env (c_frame ir))) (args q) = Some (actual q).

Lemma registered_lower ge ir q : at_lower ge ir q -> In (base q) (ge_opaque ge).
Proof.
  intros (_ & _ & _ & Check).
  exact (proj2 (proj1 (OpaqueService.check_exact ge (base q) (base q)) Check)).
Qed.
