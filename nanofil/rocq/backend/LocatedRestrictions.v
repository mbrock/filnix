(** The current selection proofs cover functions that do not allocate
    objects or call an external deallocator. We check this restriction
    on the instructions the compiler selected, then follow each call
    back to its name in the IR. *)

From Stdlib Require Import List.
From Nanofil Require Import Syntax Semantics.
From Backend Require Import Plan Regs SelectDriver SelectDirect.
Import ListNotations.

(** A variadic function can allocate an argument snapshot at entry.
    Inside a block we exclude heap and local allocations. A direct call
    must name a definition in the same module. *)
Definition restricted md x :=
  match action x with
  | Entry => variadic_func (fn x) = false
  | Instruction _ _ _ (EPlain _ (PInst (FPlain (Let _ _ (Alloc _) _)))) => False
  | Instruction n eb k (EPlain _ (PAbi acts)) =>
      (forall local, acts <> [AInitializeLocal local]) /\
      forall target res args, In (AInvoke target res args) acts ->
      forall b, nth_error (fn_blocks (fn x)) n = Some b ->
      exists r name actual rest g, call_suffix b eb k = Call r (Global name) actual :: rest /\
        find_direct name md = Some (Defined g)
  | _ => True
  end.

(** A call that resolves directly cannot reach the environment's
    implementation of free, even if the function has that name. *)
Lemma defined_call ge md name g : ge_module ge = md ->
  find_direct name md = Some (Defined g) -> find_fn ge name = Some (Defined g).
Proof. intros <- Found. unfold find_fn. now rewrite Found. Qed.
