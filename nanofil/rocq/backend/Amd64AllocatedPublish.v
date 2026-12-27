(** The register allocator can change the location of either
    address before a pointer store. After the reload, the same
    two instructions write the [[lower]] bound to the shadow
    array and the address to the object. *)

From Stdlib Require Import ZArith List.
From Nanofil Require Import Syntax.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Frame Amd64Reload Amd64Flow Amd64Publish
  Amd64AllocatedHome Amd64Callee Amd64AllocatedReload.
Import ListNotations.
Local Open Scope Z_scope.

(** These three effects run without a helper call. The byte map
    records both writes in program order. *)
Theorem allocated_publish_correct rt rc b index s p a base aux v addr lower hs :
  slots_laid_out (rc_cx rc) -> frame_encodable (rc_cx rc) -> frame_placed (rc_cx rc) s ->
  allocated_pointer rc s p a base -> saved_aux (rc_cx rc) s aux ->
  allocated_source rc s v addr lower ->
  accessible S64 a s = true -> accessible S64 (aux + (a - base)) s = true ->
  0 <= aux + (a - base) < size_modulus S64 ->
  exists t,
    run_flow rt hs (flat_map (rpointer_store_effect rc b index v (Tmp p))
                      [RootedReload; LowerWrite; AddressWrite]) s = Some (None, t, []) /\
    bytes t = write_at S64 (write_at S64 (bytes s) (aux + (a - base)) lower) a addr /\
    mapped t = mapped s /\
    (forall r, r <> RAX -> r <> RCX -> r <> RDX -> r <> R8 -> r <> RSI -> r <> R9 ->
       regs t r = regs s r).
Proof.
  intros Layout E F P Aux V.
  exact (publish_after_reload rt hs _ s a base aux addr lower
           (allocated_rooted_reload_correct rc b index s p a base aux v addr lower hs
              Layout E F P Aux V)).
Qed.
