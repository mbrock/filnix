(** We run the IR function on the argument supplied to the
    native entry point. The caller chooses any address in
    [%rdx]. The lower bound in [%rcx] represents its
    [[capability]]. We do not require a payload byte to be
    mapped in the native machine for the IR to use it. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory Runtime Semantics.
From Backend Require Import Amd64Word Amd64Machine Amd64Checks Amd64NativeHeap
  Amd64AuditWorld Amd64AuditAccess Amd64ByteFamily Amd64ByteIR Amd64ByteIRResult.
Import ListNotations.
Local Open Scope Z_scope.

(** ## The argument and its check

    A well-placed caller supplies either the null capability
    or a registered object. This rules out the external
    symbols and unknown object identities for which the
    general IR evaluator has no access decision. *)

Definition byte_argument w :=
  mkPtr (get_reg S64 RDX (initial w)) (authority w RCX).

Definition caller_check w :=
  access_res (objects w) (get_reg S64 RDX (initial w)) (authority w RCX) 8 Write 1.

Lemma caller_decision w :
  well_placed byte_bounds w ->
  caller_check w = Some ok \/ exists why, caller_check w = Some (RTrap why).
Proof.
  intro Layout.
  pose proof (entry_roots _ _ Layout RCX (or_introl eq_refl)) as Root.
  unfold caller_check. destruct Root as [|base reg Region].
  - right. now exists NullCapability.
  - unfold object_cap. destruct (read_only w base);
      unfold access_res, cap_access_res; rewrite Region;
      destruct ((_ <=? _) && (_ <=? _)); cbn [readonly_access_res].
    + right. now exists Readonly.
    + right. now exists OutOfBounds.
    + left. unfold aligned_res. now rewrite Z.mod_1_r.
    + right. now exists OutOfBounds.
Qed.

Theorem caller_success n d w :
  0 <= d < 8 -> well_placed byte_bounds w ->
  access_res (objects w) (get_reg S64 RDX (initial w)) (authority w RCX) 8 Write 1 = Some ok ->
  byte_run n d (objects w) (byte_argument w) (byte_written n (objects w) (byte_argument w))
    (Ret (WInt (byte_value n d))).
Proof.
  intros Range Layout Grant.
  apply byte_success; [exact Range|exact (addresses_fit _ _ Layout)|exact Grant].
Qed.

Theorem caller_trap n d w why :
  0 <= d < 8 -> well_placed byte_bounds w ->
  access_res (objects w) (get_reg S64 RDX (initial w)) (authority w RCX) 8 Write 1 =
    Some (RTrap why) ->
  byte_run n d (objects w) (byte_argument w) (objects w) (Trap why).
Proof.
  intros _ _ Denied. apply byte_trap.
  - exact (get_reg_range S64 RDX (initial w)).
  - exact Denied.
Qed.

(** ## All executions of the IR

    The result depends only on the entry check, the literal
    and the byte index. We establish existence and uniqueness
    for arbitrary caller memory. The IR needs no invariant
    equating that memory with the native stack and thread. *)

Definition caller_result n d w m' o :=
  match caller_check w with
  | Some (RVal _) =>
      m' = byte_written n (objects w) (byte_argument w) /\
      o = Ret (WInt (byte_value n d))
  | Some (RTrap why) => m' = objects w /\ o = Trap why
  | _ => False
  end.

Theorem caller_result_iff n d w m' o :
  0 <= d < 8 -> well_placed byte_bounds w ->
  (byte_run n d (objects w) (byte_argument w) m' o <-> caller_result n d w m' o).
Proof.
  intros Range Layout. unfold caller_result.
  destruct (caller_decision _ Layout) as [Grant|[why Denied]].
  - rewrite Grant. exact (byte_success_iff n d _ (byte_argument w) _ _ Range
      (addresses_fit _ _ Layout) Grant).
  - rewrite Denied. exact (byte_trap_iff n d _ (byte_argument w) why _ _
      (get_reg_range S64 RDX (initial w)) Denied).
Qed.

Corollary caller_input_iff n d w m p m' o :
  0 <= d < 8 -> well_placed byte_bounds w ->
  ptr_addr p = get_reg S64 RDX (initial w) -> ptr_cap p = authority w RCX ->
  m = objects w ->
  (byte_run n d m p m' o <-> caller_result n d w m' o).
Proof.
  intros Range Layout Address Cap ->.
  assert (p = byte_argument w) by (destruct p; unfold byte_argument; now rewrite <- Address, <- Cap).
  subst p. now apply caller_result_iff.
Qed.

Theorem caller_terminates n d w :
  0 <= d < 8 -> well_placed byte_bounds w ->
  exists m' o, byte_run n d (objects w) (byte_argument w) m' o /\
    caller_result n d w m' o /\
    forall m'' o', byte_run n d (objects w) (byte_argument w) m'' o' -> m'' = m' /\ o' = o.
Proof.
  intros Range Layout.
  pose proof (fun m o => caller_result_iff n d w m o Range Layout) as Result.
  destruct (caller_decision _ Layout) as [Grant|[why Denied]].
  - exists (byte_written n (objects w) (byte_argument w)),(Ret (WInt (byte_value n d))).
    split; [exact (caller_success _ _ _ Range Layout Grant)|].
    split; [unfold caller_result; rewrite Grant; now split|].
    intros m'' o' Run. apply Result in Run. unfold caller_result in Run. now rewrite Grant in Run.
  - exists (objects w),(Trap why). split; [exact (caller_trap _ _ _ _ Range Layout Denied)|].
    split; [unfold caller_result; rewrite Denied; now split|].
    intros m'' o' Run. apply Result in Run. unfold caller_result in Run. now rewrite Denied in Run.
Qed.
