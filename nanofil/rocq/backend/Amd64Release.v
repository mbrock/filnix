(** A procedure can allocate an object and call
    [free] with its base address. The IR leaves the
    identity of the [[object]] in memory and closes
    its bounds. A pointer through any alias then loses
    its permission to read and write the payload. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Checks Amd64Flow Amd64Procedure Amd64LoopAttempt
  Amd64NativeHeap Amd64Poll Amd64AuditWorld Amd64AuditState Amd64AuditTransfer
  Amd64AuditRegisters Amd64AuditClaims Amd64AuditCheck Amd64AuditAlloc
  Amd64AuditAllocFresh Amd64AuditAllocWorld.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition released_region w e :=
  mkRegion (allocation_id w e) (allocation_base e) Heap Freed.

Definition released_heap w e :=
  let m := enlarged_heap w e in
  mkMem (m_bytes m) (released_region w e :: m_regions (objects w)) (m_aux m) (atomic_address m).

Definition release_pointer w e :=
  WPtr (mkPtr (allocation_base e) (Obj (allocation_id w e))).

Theorem release_ir a w e :
  allocation_result a w e ->
  free_res (release_pointer w e) (enlarged_heap w e) = Some (ok,released_heap w e) /\
  free_res (release_pointer w e) (released_heap w e) =
    Some (RTrap DoubleFree,released_heap w e).
Proof.
  intro Done. pose proof (allocation_small _ _ _ Done).
  cbn [release_pointer free_res ptr_cap ptr_addr cap_free_res].
  unfold object_free_res, replace_region.
  rewrite (proj2 (Z.eqb_neq (allocation_base e) 0) ltac:(lia)), enlarged_new. change (addr (allocation_id w e)) with (allocation_base e). rewrite Z.eqb_refl.
  cbn [released_heap allocated enlarged_heap m_regions remove_region object_region
    released_region r_id].
  change (new_id (cleared_heap w e) (allocation_base e)) with (allocation_id w e). rewrite !oid_eqb_refl. now split.
Qed.

Lemma released_new w e :
  object_region (allocation_id w e) (m_regions (released_heap w e)) = Some (released_region w e).
Proof. cbn [released_heap m_regions object_region released_region r_id]. now rewrite oid_eqb_refl. Qed.

Theorem release_revokes w e p n need alignment :
  0 < n ->
  access_res (released_heap w e) p (Obj (allocation_id w e)) n need alignment =
    Some (RTrap OutOfBounds) /\
  access_res (released_heap w e) p (Ro (allocation_id w e)) n need alignment =
    Some (RTrap OutOfBounds).
Proof.
  intro Positive. unfold access_res, cap_access_res. rewrite released_new.
  cbn [released_region r_end addr allocation_id new_id].
  destruct ((_ <=? _) && (_ <=? _)) eqn:Test; [|now split].
  rewrite andb_true_iff, !Z.leb_le in Test. lia.
Qed.

(** ## The helper contract

    The ABI supplies the thread, the calling convention
    tag and the two words of the pointer. The helper
    can change its volatile registers and the object's
    header. We specify the new upper bound and free bit
    through the existing header predicate. *)

Definition release_target := "pizlonatedFI1065_free".

Definition release_arguments a w e v :=
  get_reg S64 RDI v = thread w /\ get_reg S64 RSI v = 0 /\
  get_reg S64 RDX v = allocation_base e /\ get_reg S64 RCX v = allocation_base e /\
  sp w - stack_depth a <= get_reg S64 RSP v <= sp w - 8 /\
  get_reg S64 RSP v mod 16 = 0.

Record release_result w e v t : Prop := {
  release_header : header_at (set_reg S64 RCX (allocation_base e) t)
    (allocation_base e) (released_region w e) false;
  release_registers : kept_regs v t caller_saved;
  release_mapping : mapped t = mapped v;
  release_outside : forall x,
    x < allocation_base e - 16 \/ allocation_base e <= x -> bytes t x = bytes v x
}.

Definition released_world w e t :=
  let old := enlarged_world w e in
  let base := initial old in
  World (mkMachineState (regs base) (flags t) (bytes t) (mapped t) (x87 t) (xmm_bits t))
    (released_heap w e) (read_only old) (authority old).

(** A returning helper must reject a second release.
    We inspect the old free bit to state this condition.
    Polls after a return must also preserve the new
    header. These are assumptions about the runtime. *)

Definition release_contract a w rt :=
  forall e v t, allocation_event a w rt e -> allocation_result a w e ->
    release_arguments a w e v -> call_helper rt release_target v = Some t ->
    Z.testbit (read_at S8 (bytes v) (allocation_base e - 2)) 2 = false /\
    release_result w e v t /\
    poll_contract (enlarged_bounds a) (released_world w e t) rt.
