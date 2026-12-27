(** We identify the authority used by the store and
    by the byte load. Both instructions rely on the
    pointer that arrived in the third and fourth integer
    argument registers.

    The store check establishes permission for eight
    bytes. At the load we recover this same permission
    and restrict it to the byte at the actual address. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Coverage.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Flow Amd64LoopAttempt Amd64AuditState
  Amd64AuditWorld Amd64AuditClaims Amd64AuditFacts Amd64AuditSpans
  Amd64AuditAccess Amd64AuditCheck Amd64AuditABIRun Amd64Location
  Amd64ByteFamily Amd64ByteCertificate Amd64LocationByte.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## A permission that crosses a jump

    The short store immediately follows the last
    comparison. The wide store has an intervening move.
    In both cases the next block already knows the full
    permission before executing the byte load. *)

Definition original_span := Span RCX (Origin RDX 0) 8 Write 1.

Definition verified_store_row form d :=
  let pc := byte_store_pc form in
  match nth_error (byte_certificate form d) pc with
  | Some (Some k) =>
      has_origin (Origin RDX 0) (known_reg (words k) RAX) &&
      has_origin (Origin RCX 0) (known_reg (words k) RCX) &&
      knows (claims (learn byte_bounds (byte_template form d) pc byte_context k)) original_span
  | _ => false
  end.

Definition verified_load_row form d :=
  match nth_error (byte_certificate form d) (S (byte_reuse_pc form)) with
  | Some (Some k) => knows (claims k) original_span
  | _ => false
  end.

Lemma permission_rows form d :
  0 <= d < 8 -> verified_store_row form d = true /\ verified_load_row form d = true.
Proof.
  intro Range. destruct form as [i|i]; each_byte d Range; vm_compute; now split.
Qed.

Definition argument_can_store w :=
  access_res (objects w) (get_reg S64 RDX (initial w)) (authority w RCX) 8 Write 1 = Some ok.

Lemma original_permission w k v :
  holds_all byte_bounds w k v ->
  knows (claims k) original_span = true -> argument_can_store w.
Proof.
  intros (_ & _ & _ & Claims) Known.
  rewrite Forall_forall in Claims. apply knows_spec in Known.
  destruct (Claims _ Known) as (_ & _ & _ & _ & Pass).
  rewrite input_word in Pass. exact Pass.
Qed.

Lemma byte_claim_table n d :
  0 <= d < 8 ->
  location_table byte_bounds (byte_template (choose_store n) d) byte_entry
    (byte_certificate (choose_store n) d).
Proof.
  intro Range. apply (abi_location_table _ _ _ byte_context).
  exact (byte_checked _ _ (store_fits n) Range).
Qed.

(** ## The memory operands

    A missing byte can cause an instruction to fault.
    We use the address at the attempted access and
    the authority that came with the input pointer.
    Neither proof requires that the instruction succeed. *)

Theorem byte_store_inputs n d w rt hs tick v :
  0 <= d < 8 -> well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
  arrives rt hs byte_entry (byte_template (choose_store n) d) (initial w) tick
    (byte_store_pc (choose_store n)) v ->
  get_reg S64 RAX v = get_reg S64 RDX (initial w) /\
  get_reg S64 RCX v = get_reg S64 RCX (initial w) /\
  original_words w v /\
  access_res (objects w) (get_reg S64 RAX v) (authority w RCX) 8 Write 1 = Some ok.
Proof.
  intros Range Layout Poll Seen.
  destruct (byte_claim_table n d Range _ _ _ Layout Poll _ _ _ Seen) as (k & At & Valid).
  pose proof (proj1 (permission_rows (choose_store n) d Range)) as Store.
  unfold verified_store_row in Store. rewrite At in Store.
  rewrite !andb_true_iff, !has_origin_eq in Store.
  destruct Store as [[Addr Base] Span].
  pose proof (holds_reg _ _ _ (proj1 (proj2 Valid)) _ _ Addr) as Address.
  rewrite input_word in Address. split; [exact Address|]. split.
  - exact (root_in_register _ _ _ _ _ Valid Base).
  - split.
    + refine (byte_original _ _ _ _ _ _ _ _ Range _ Layout Poll Seen).
      right. right. now left.
    + rewrite Address.
      exact (original_permission _ _ _
        (learn_sound _ _ _ _ _ _ _ _ _ byte_context _ Layout Seen Valid) Span).
Qed.

Lemma argument_byte w d :
  well_placed byte_bounds w -> 0 <= d < 8 -> argument_can_store w ->
  access_res (objects w) (raw_address (get_reg S64 RDX (initial w)) d)
    (authority w RCX) 1 Read 1 = Some ok.
Proof.
  intros Layout Range Pass.
  apply (cap_access_covered _ _ _ 0 8 Write 1 _ _ _ _ (addresses_fit _ _ Layout)).
  - unfold raw_address. rewrite Z.add_0_r, Z.mod_small by apply get_reg_range. exact Pass.
  - lia.
  - lia.
  - lia.
  - lia.
  - reflexivity.
  - apply Z.mod_1_r.
  - reflexivity.
Qed.

Theorem byte_load_permission n d w rt hs tick v :
  0 <= d < 8 -> well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
  arrives rt hs byte_entry (byte_template (choose_store n) d) (initial w) tick
    (S (byte_reuse_pc (choose_store n))) v ->
  get_reg S64 RAX v = raw_address (get_reg S64 R10 v) d /\
  access_res (objects w) (get_reg S64 R10 v) (authority w RCX) 8 Write 1 = Some ok /\
  access_res (objects w) (get_reg S64 RAX v) (authority w RCX) 1 Read 1 = Some ok.
Proof.
  intros Range Layout Poll Seen.
  destruct (byte_claim_table n d Range _ _ _ Layout Poll _ _ _ Seen) as (k & At & Valid).
  pose proof (proj2 (permission_rows (choose_store n) d Range)) as Load.
  unfold verified_load_row in Load. rewrite At in Load.
  pose proof (original_permission _ _ _ Valid Load) as Store.
  destruct (byte_load_inputs _ _ _ _ _ _ _ Range Layout Poll Seen)
    as (Address & _ & _ & Home & _).
  rewrite Address, Home. exact (conj eq_refl (conj Store (argument_byte _ _ Layout Range Store))).
Qed.
