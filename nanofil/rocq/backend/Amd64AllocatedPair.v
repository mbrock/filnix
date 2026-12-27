(** After [[fusion]] the register allocator can combine a checked
    access with the preceding pointer arithmetic. We consider the
    case where it keeps the access as one instruction of its own.
    We compare the two IR steps with the lines that the allocator
    emits for that instruction. *)

From Stdlib Require Import ZArith List Bool.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Backend Require Fuse.
From Backend Require Import Text Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Frame Amd64Checks Amd64Access Amd64Flow Amd64IR Amd64Pair
  Amd64Covering Amd64AllocatedHome Amd64AllocatedCheck.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The selector must consume the [[check]] and its [[raw-access|raw
    access]]. The allocated instruction then runs with the same
    choice of undefined flags as its stack counterpart. *)
Definition emitted_allocated_pair rt hs rc b i s first raw rest single proofs :=
  match Fuse.fused_step single proofs first (raw :: rest) with
  | Some (f,true) => run_flow rt hs (reinst_lines rc b (EPlain i (PInst f))) s
  | _ => None
  end.

Definition allocated_pair_agrees ge cfg b rest j e m first raw rt hs rc i s
    verdict failure e' m' post :=
  forall single proofs,
    agree verdict (two_steps ge (at_code cfg b (first :: raw :: rest) j e m))
      (emitted_allocated_pair rt hs rc b i s first raw rest single proofs)
      s failure (at_code cfg b rest j e' m') post.

(** The proof of the access begins with its two pointer words
    already in registers. A failed check bypasses the access
    entirely, including any calls to runtime helpers. *)
Lemma allocated_pair ge cfg b rest j e m p q earlier side raw ac rt hs rc i s
    a base c z n rights al out m' (post : machine -> calls -> Prop) :
  let cx := rc_cx rc in
  let first := aligned_test p q earlier side n rights al in
  let prefix := allocated_prefix rc p side n rights al in
  supported_check n al -> Z.of_nat (size_bytes z) <= n ->
  test_inputs e p earlier side a c ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  allocated_pointer rc s p a base -> heap_operand cx s m a n base c side ->
  Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac ->
  Fuse.access_offset ac = 0 -> access_place ac = AtValue (Tmp p) ->
  avoids (failure_label_aligned cx n rights al) (rraw_access rc b (decimal i) ac) = true ->
  (access_res m a c n rights al = Some ok ->
    step ge (at_code cfg b (raw :: rest) j (put q (WPtr (mkPtr a c)) e) m) =
      Next (at_code cfg b rest j out m') /\
    forall u, scratch_only s u -> bytes u = bytes s -> get_reg S64 RAX u = a ->
      get_reg S64 RCX u = base -> ready cx u m a z ->
      exists t trace, run_flow rt (advance hs prefix) (rraw_access rc b (decimal i) ac) u =
        Some (None,t,trace) /\ post t trace) ->
  allocated_pair_agrees ge cfg b rest j e m first raw rt hs rc i s
    (access_res m a c n rights al) (failure_label_aligned cx n rights al) out m' post.
Proof.
  intros cx first prefix N Size Env L E F Ptr Obj Select Zero Place Skip Good single proofs.
  unfold emitted_allocated_pair, first.
  rewrite select_check, (fuse_check_access side p q earlier n rights al raw ac rest
                          N Select Zero), (allocated_access_lines _ _ _ _ _ _ _ _ _ Place).
  exact (covering_pair_after_selection ge cfg b rest j e m p q earlier side raw rt hs cx s
           prefix _ a base c z n rights al out m' post N Size Env
           (allocated_address_exact _ _ _ _ _ Ptr) (operand_prior _ _ _ _ _ _ _ _ Obj)
           (allocated_checked_span rc s m p a base c side n rights al hs N L E F Ptr Obj)
           (avoids_allocated_prefix _ _ _ _ _ _ _ N) Skip Good).
Qed.
