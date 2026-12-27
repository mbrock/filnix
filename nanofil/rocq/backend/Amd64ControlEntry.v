(** The local [[check]], the pointer load and the pointer
    store each contain internal branches. We match the
    branches to their labels in the emitted instructions.
    One count over the whole procedure then establishes
    the entry condition for every such sequence. *)

From Stdlib Require Import String List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout EmitInst Regs
  Amd64LoopGuard Amd64LoopPointerEntry Amd64LoopPointerLoad
  Amd64PointerReadAttemptEntry Amd64PointerStoreAttemptWrite
  Amd64NativeReuseSetup Amd64LocalAccess Amd64LocalAccessGuard
  Amd64ControlTargets.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The shadow lookup

    A missing shadow array takes one branch. A direct lower
    bound and a resolved lower bound reach the address read
    along two different branches. *)

Local Ltac protect_targets :=
  split; [do 3 eexists; reflexivity|];
  intros name Here;
  repeat match type of Here with
  | In _ (_ :: _) =>
      let At := fresh "At" in
      destruct Here as [At|Here]; [first [discriminate At|injection At as <-]|]
  end;
  try contradiction;
  (eexists; split; [rewrite local_label_limit by reflexivity; reflexivity|];
  cbn [references reference ins ins0 sym branch_target label];
  rewrite !String.eqb_refl; lia).

Lemma shadow_protected cx b index :
  protected_region (shadow_prefix cx b index).
Proof.
  unfold shadow_prefix, pointer_load_effect, aux_of_lower.
  cbn [app]. protect_targets.
Qed.

Theorem checked_read_entry code entry first cx b index :
  checked_targets code entry = true ->
  placed_at code first (read_region cx b index) ->
  single_entry code entry first (first+16) = true.
Proof.
  intros Checked Here.
  pose proof (proj1 (placed_split _ _ _ _ Here)) as Prefix.
  eapply checked_region_entry; [exact Checked|exact Prefix|apply shadow_protected|].
  change (first + 15 <= first + 16 <= S (first + 15)). lia.
Qed.

(** ## The store helpers

    A store skips allocation if the object already has a
    shadow array. Two more branches can skip the write
    barrier. The last label is just before the reload of
    the destination pointer. *)

Local Lemma load_slot_line cx k r :
  exists op size args, slot_load cx k r = [Ins op size args].
Proof.
  unfold slot_load, with_slot. destruct (slot cx k); do 3 eexists; reflexivity.
Qed.

Local Lemma store_slot_line cx k r :
  exists op size args, slot_store cx r k = [Ins op size args].
Proof.
  unfold slot_store, with_slot. destruct (slot cx k); do 3 eexists; reflexivity.
Qed.

Local Lemma lower_load_line cx v r :
  exists op size args, lower_load cx v r = [Ins op size args].
Proof.
  destruct v; [apply load_slot_line| |]; do 3 eexists; reflexivity.
Qed.

Lemma prepare_protected em b index p v :
  protected_region (prepare_store em b index p v).
Proof.
  unfold prepare_store, pointer_store_effect, aux_of_lower.
  destruct (load_slot_line (reuse_context em) KThread "rdi") as (load & sz & args & ->).
  destruct (store_slot_line (reuse_context em) KAux "rdx") as (store & k & dst & ->).
  destruct (lower_load_line (reuse_context em) v "rsi") as (lower & j & src & ->).
  cbn [app]. protect_targets.
Qed.

Theorem checked_store_entry code entry first em b index p v :
  checked_targets code entry = true ->
  placed_at code first (prepare_store em b index p v) ->
  single_entry code entry first (S (reload_position first em b index p v)) = true.
Proof.
  intros Checked Here.
  exact (checked_single_entry _ _ _ _ Checked Here (prepare_protected _ _ _ _ _)).
Qed.

Theorem checked_store_lines code entry first em b index p v :
  checked_targets code entry = true ->
  placed_at code first (store_lines em b index p v) ->
  single_entry code entry first (S (reload_position first em b index p v)) = true.
Proof.
  intros Checked Here. apply checked_store_entry; [exact Checked|].
  exact (proj1 (placed_split _ _ _ _ Here)).
Qed.

(** ## The local offset

    The local guard has three conditional jumps to the failure
    handler. One unconditional jump leads to the instructions
    that compute the two addresses. The count covers both
    labels even when the offset is out of bounds. *)

Lemma local_protected cx b index off extent n al origin :
  let fail := local_label cx b index "localfail" in
  let good := local_label cx b index "localok" in
  protected_region
    (local_prefix cx off extent n al fail ++ local_exits fail good origin).
Proof.
  cbv zeta. unfold local_prefix, local_tests, local_exits.
  cbn [load class_half app]. protect_targets.
Qed.

Theorem checked_local_guard code entry pc cx b index id obj off n r al :
  checked_targets code entry = true ->
  nm_find id (cx_locals cx) = Some obj ->
  placed_at code pc (local_guard cx b index id off n r al) ->
  single_entry code entry pc (pc+18) = true.
Proof.
  intros Checked Found Here. unfold local_guard in Here.
  rewrite (local_check_parts _ _ _ _ _ _ _ _ _ Found), app_assoc in Here.
  pose proof (proj1 (placed_split _ _ _ _ Here)) as Prefix.
  eapply checked_region_entry; [exact Checked|exact Prefix|apply local_protected|].
  change (pc+17 <= pc+18 <= S (pc+17)). lia.
Qed.

Theorem checked_local_entry code entry pc cx b index id obj off n r al :
  checked_targets code entry = true ->
  nm_find id (cx_locals cx) = Some obj ->
  placed_at code pc (local_guard cx b index id off n r al) ->
  local_entry code entry pc obj off n al = true.
Proof.
  intros Checked Found Here. apply orb_true_iff. right.
  exact (checked_local_guard _ _ _ _ _ _ _ _ _ _ _ _ Checked Found Here).
Qed.
