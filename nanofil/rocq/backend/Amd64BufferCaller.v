(** The typed entry takes an address and a capability.
    The address can contain any bits. The capability
    must represent the null capability or an object
    in the caller's region table. The IR check thus
    has a definite answer for every caller in the
    native model. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics Validate.
From Backend Require Import Amd64Word Amd64Machine Amd64Checks Amd64NativeHeap
  Amd64AuditWorld Amd64AuditArea Amd64AuditAccess Amd64PatchCode
  Amd64WordMoves Amd64MovesIR.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition buffer_base w := get_reg S64 RDX (initial w).
Definition buffer_argument w := mkPtr (buffer_base w) (authority w RCX).
Definition buffer_check n w := access_res (objects w) (buffer_base w) (authority w RCX) n Write 1.

Lemma buffer_decision n w :
  well_placed patch_bounds_abi w ->
  buffer_check n w = Some ok \/ exists why, buffer_check n w = Some (RTrap why).
Proof.
  intro Layout.
  pose proof (entry_roots _ _ Layout RCX (or_introl eq_refl)) as Root.
  unfold buffer_check. destruct Root as [|base reg Region].
  - right. now exists NullCapability.
  - unfold object_cap. destruct (read_only w base);
      unfold access_res, cap_access_res; rewrite Region;
      destruct ((_ <=? _) && (_ <=? _)); cbn [readonly_access_res].
    + right. now exists Readonly.
    + right. now exists OutOfBounds.
    + left. unfold aligned_res. now rewrite Z.mod_1_r.
    + right. now exists OutOfBounds.
Qed.

Lemma buffer_allowed n w :
  well_placed patch_bounds_abi w -> buffer_check n w = Some ok ->
  span_allowed (objects w) (buffer_argument w) n.
Proof. intros Layout Grant. exact (conj (addresses_fit _ _ Layout) Grant). Qed.

Definition in_buffer n w x := buffer_base w <= x < buffer_base w + n.

Lemma buffer_data n w x :
  well_placed patch_bounds_abi w -> buffer_check n w = Some ok ->
  in_buffer n w x -> payload_cell w x.
Proof.
  intros Layout Grant Inside. unfold in_buffer in Inside.
  destruct (root_payload _ _ RCX _ _ _ _ Layout (or_introl eq_refl) Grant)
    as (root & reg & Root & Found & Bounds & Last & _).
  pose proof (root_address _ _ _ Layout Root). exists (root_id w root),reg. split; [exact Found|]. lia.
Qed.

Definition move_after w ms := moved_memory (buffer_base w) (objects w) ms.

Definition move_observation n s d ms w memory' result :=
  match buffer_check n w with
  | Some (RVal _) => memory' = move_after w (moves s d ms) /\ result = RetVoid
  | Some (RTrap why) => memory' = objects w /\ result = Trap why
  | _ => False
  end.

Theorem moves_observed n s d ms w memory' result :
  move_bounds n s d ms -> well_placed patch_bounds_abi w ->
  (move_run n s d ms (objects w) (buffer_argument w) memory' result <->
     move_observation n s d ms w memory' result).
Proof.
  intros Valid Layout. unfold move_observation.
  destruct (buffer_decision n w Layout) as [Pass|[why Denied]].
  - rewrite Pass. now apply successful_moves, buffer_allowed.
  - rewrite Denied. apply trapped_moves.
    + exact (get_reg_range S64 RDX (initial w)).
    + exact Denied.
Qed.

Theorem moves_terminate n s d ms w :
  move_bounds n s d ms -> well_placed patch_bounds_abi w ->
  exists memory' result, move_run n s d ms (objects w) (buffer_argument w) memory' result /\
    forall memory'' other,
      move_run n s d ms (objects w) (buffer_argument w) memory'' other ->
      memory'' = memory' /\ other = result.
Proof.
  intros Valid Layout.
  setoid_rewrite (moves_observed _ _ _ _ _ _ _ Valid Layout).
  unfold move_observation. destruct (buffer_decision n w Layout) as [Pass|[why Denied]].
  - rewrite Pass. eexists. eexists. split; [now split|auto].
  - rewrite Denied. eexists. eexists. split; [now split|auto].
Qed.
