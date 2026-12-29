(** A checked pointer store may enter the runtime twice. The code
    has to recover both pointers after the last call, then write the
    [[lower]] bound before the address. We follow the full instruction
    from the destination in the frame to the resulting object.

    A failed [[check]] skips all these effects. We make no assumptions
    about the source or the runtime in that case. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax Values Memory.
From Nanofil Require Ops Validate.
From Backend Require Import Text Asm Plan Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Frame Amd64Checks Amd64Flight Amd64Access
  Amd64Flow Amd64PointerCheck Amd64Reload Amd64Shadow Amd64Published
  Amd64StoreFrame Amd64StoreContracts Amd64StoreEffects Amd64FailAccess.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The destination and the source

    A successful check identifies a writable region. The caller
    provides the source pointer and the contracts for any helpers
    the store will need. *)

Definition fused_pointer_store cx b i p side v :=
  inst_lines cx b i (PInst (FFused (aligned_check side 8 Write 8)
    (AStorePointer 0 v (AtValue (Tmp p)) Validate.store_effects))).

Definition stored_mem m a (x : ptr) :=
  store_aux (store_bytes m a 8 (ptr_addr x)) a (ptr_cap x).

Lemma store_operands cx s u p a base v addr lower :
  scratch_only s u -> bytes u = bytes s ->
  pointer_slot cx s p a base -> stored_pointer cx s v addr lower ->
  pointer_slot cx u p a base /\ stored_pointer cx u v addr lower.
Proof.
  intros [_ G] B Ptr Val.
  assert (R : regs u RBP = regs s RBP) by (apply G; discriminate).
  split.
  - exact (stored_pointer_preserved cx s u (Tmp p) a base R B Ptr).
  - exact (stored_pointer_preserved cx s u v addr lower R B Val).
Qed.

(** No read-only object, even one containing the whole word,
    can pass the write check. *)
Lemma writable_destination cx s m a base c side :
  heap_operand cx s m a 8 base c side -> access_res m a c 8 Write 8 = Some ok ->
  exists i, base = addr i /\ c = Obj i /\ exists r, object_region i (m_regions m) = Some r.
Proof.
  intros Obj' Access. destruct Obj' as [|base r ro side H R Payload Prior].
  - discriminate Access.
  - destruct ro.
    + unfold access_res, cap_access_res, object_cap in Access. rewrite R in Access.
      destruct ((addr base <=? a) && (a + 8 <=? r_end r)); discriminate.
    + exists base; repeat split. now exists r.
Qed.

(** The requirements depend only on the region we find in the IR.
    A failed access needs neither a value to store nor a mapped
    auxiliary slot. *)
Definition store_inputs rt cx s m p a base v (x : ptr) symbols thread off marking :=
  stored_pointer cx s v (ptr_addr x) (native_lower symbols (ptr_cap x)) /\
  encodable_cap symbols (ptr_cap x) /\
  forall i r, base = addr i -> object_region i (m_regions m) = Some r ->
    store_requirements rt cx s m p a base r false v (native_lower symbols (ptr_cap x))
      thread off marking.

(** ## The fused instruction

    The check leaves the caller's frame in place. The code can
    therefore use its saved [[root]] slots even when a helper call
    changes every caller-saved register. *)

Theorem fused_pointer_store_correct rt hs cx b i s m p a base c side v x symbols
    thread off marking :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  pointer_slot cx s p a base -> heap_operand cx s m a 8 base c side ->
  (access_res m a c 8 Write 8 = Some ok ->
    store_inputs rt cx s m p a base v x symbols thread off marking) ->
  exists t trace,
    let run := run_flow rt hs (fused_pointer_store cx b i p side v) s in
    match access_res m a c 8 Write 8 with
    | Some (RVal _) =>
        run = Some (None,t,trace) /\
        Ops.pointer_store_effects a x m Validate.store_effects = Some (stored_mem m a x) /\
        store_trace rt s base thread (native_lower symbols (ptr_cap x)) marking trace /\
        exists id r, base = addr id /\ c = Obj id /\ object_region id (m_regions m) = Some r /\
          store_result cx s t m a base r false (ptr_addr x) symbols (ptr_cap x) off
    | Some (RTrap _) =>
        run = Some (Some (failure_label_aligned cx 8 Write 8),t,trace) /\ trace = [] /\
        bytes t = bytes s /\ scratch_only s t /\
        get_reg S64 RAX t = a /\ get_reg S64 RCX t = base
    | _ => False
    end.
Proof.
  intros L E F Ptr Obj' Valid.
  set (xs := prefix_lines_aligned cx p side 8 Write 8).
  set (ys := raw_access cx b (decimal i)
                (AStorePointer 0 v (AtValue (Tmp p)) Validate.store_effects)).
  assert (Code : fused_pointer_store cx b i p side v = xs ++ ys).
  { unfold fused_pointer_store, xs, ys, prefix_lines_aligned. destruct side;
      cbn [aligned_check inst_lines access_place]; now rewrite app_assoc. }
  rewrite Code.
  destruct (pointer_prefix rt hs cx s m p a base c side Write L E F Ptr Obj')
    as [u [Keep [B [A [C H]]]]].
  destruct (access_res m a c 8 Write 8) as [[[]|why|why]|] eqn:Access; try contradiction.
  - destruct (writable_destination _ _ _ _ _ _ _ Obj' Access) as (id & Lower & Cap & r & Region).
    destruct (Valid eq_refl) as [V [Enc Req]].
    destruct (store_operands _ _ _ _ _ _ _ _ _ Keep B Ptr V) as [Dest Val].
    destruct Keep as [M G]. destruct H as [Run [_ [Range _]]].
    assert (R : regs u RBP = regs s RBP) by (apply G; discriminate).
    pose proof (frame_placed_preserved cx s u F R M) as Placed.
    pose proof (store_requirements_kept _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      B M R (Req id r Lower Region)) as Runtime.
    destruct (store_effects_correct rt (advance hs xs) cx b (decimal i) u m p a base r
      false v (ptr_addr x) symbols (ptr_cap x) thread off marking L E Placed C Range
      Dest Val Enc Runtime) as [t [trace [Store [Calls Result]]]].
    exists t, trace. split.
    + exact (flow_continue rt hs xs ys s u t [] trace None Run Store).
    + split; [reflexivity|]. split.
      * eapply store_trace_kept; eassumption.
      * exists id,r. split; [exact Lower|]. split; [exact Cap|]. split; [exact Region|].
        eapply store_result_kept; eassumption.
  - exists u, []. split; [|auto]. apply flow_exit; [exact H|].
    apply avoids_raw_access.
Qed.
