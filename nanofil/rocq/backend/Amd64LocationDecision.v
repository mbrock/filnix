(** We run the emitted bounds check on the pointer
    from the caller. A successful IR check reaches the
    native store. A failed check enters the reporting
    block and rules out any visit to the store or load.

    The native check reads metadata through the live
    machine registers. The caller supplies the headers
    at entry. The procedure proof preserves them up to
    this visit. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Layout EmitInst Amd64Word Amd64Machine Amd64Step
  Amd64Checks Amd64Access Amd64ProcedureLoop Amd64Flow Amd64Procedure Amd64Guarded Amd64LoopGuard Amd64LoopAttempt
  Amd64NativeHeap Amd64AuditWorld Amd64AuditLines Amd64AuditGuardArrival
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditCheck Amd64AuditABIRun Amd64ByteFamily
  Amd64ByteCertificate Amd64LocationByte Amd64LocationPermission.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The two destinations

    The wide store materializes its immediate in a
    register. This extra instruction moves both the
    store and the failure block one line forward. *)

Definition byte_failure_pc form :=
  match form with ShortStore _ => 41%nat | WideStore _ => 42%nat end.

Definition byte_guard := guard_lines byte_context None 8 Write 1.

Lemma byte_guard_site form d :
  0 <= d < 8 ->
  placed_at (byte_template form d) 16 byte_guard /\
  label_pc (byte_template form d) (failure_label_aligned byte_context 8 Write 1) =
    Some (byte_failure_pc form).
Proof.
  intro Range. rewrite <- instructions_at_spec.
  destruct form as [i|i]; each_byte d Range; vm_compute; now split.
Qed.


Definition literal_store_pc form pc :=
  match form with ShortStore _ => pc | WideStore _ => S pc end.

Lemma materialize_store form code pc rt hs s tick v :
  fits_store form = true ->
  nth_error code pc = hd_error (store_lines form) ->
  arrives rt hs byte_entry code s tick pc v ->
  exists k t, (tick <= k <= S tick)%nat /\
    arrives rt hs byte_entry code s k (literal_store_pc form pc) t.
Proof.
  intros Fits Position Seen. destruct form as [i|i].
  - exists tick,v. split; [lia|exact Seen].
  - destruct (store_decode _ Fits) as (name & suffix & args & Here & Decode).
    rewrite <- Position in Here.
    exists (S tick), (set_reg S64 RDX (wrap S64 i) v). split; [lia|].
    refine (ArriveNext _ _ _ _ _ _ _ _ _ _ _ None _ _ Seen Here _ eq_refl).
    rewrite (audit_decode_sound _ _ _ _ _ Decode). reflexivity.
Qed.

Definition argument_result w :=
  access_res (objects w) (get_reg S64 RDX (initial w)) (authority w RCX) 8 Write 1.

Lemma argument_guard a w u :
  In RCX (root_registers a) ->
  well_placed a w -> intact a w u ->
  get_reg S64 RAX u = get_reg S64 RDX (initial w) ->
  get_reg S64 RCX u = get_reg S64 RCX (initial w) ->
  exists pass, access_decision (argument_result w) = Some pass /\
    decides byte_guard u (failure_label_aligned byte_context 8 Write 1) pass.
Proof.
  intros Root Layout Intact Addr Lower.
  pose proof (headers_at_operand _ _ _ _ _ _ (intact_headers _ _ _ Layout Intact)
    (entry_roots _ _ Layout RCX Root) eq_refl eq_refl Lower) as Input.
  refine (guard_decides byte_context u _ _ _ _ None 8 Write 1 _ Input Addr Lower I).
  unfold supported_check. lia.
Qed.


(** ## Progress at the guard

    Each arrival at the check has a continuation for
    the chosen sequence of flag values. The proof uses
    the label lookup in the actual file, including the
    failure block after the return. *)

Lemma branch_to_literal form code first failure store w rt hs tick u :
  fits_store form = true ->
  nth_error code (first + 11) = hd_error (store_lines form) ->
  literal_store_pc form (first + 11)%nat = store ->
  placed_at code first byte_guard ->
  label_pc code (failure_label_aligned byte_context 8 Write 1) = Some failure ->
  arrives rt hs byte_entry code (initial w) tick first u ->
  (exists pass, access_decision (argument_result w) = Some pass /\
    decides byte_guard u (failure_label_aligned byte_context 8 Write 1) pass) ->
  exists pass k v, access_decision (argument_result w) = Some pass /\
    (tick < k <= tick + 12)%nat /\
    arrives rt hs byte_entry code (initial w) k (if pass then store else failure) v.
Proof.
  intros Fits Position <- Here Label Seen (pass & Answer & Decision).
  destruct (guard_arrives _ _ _ _ _ _ _ _ byte_context None 8 Write 1 _ _ _
    Seen Here Decision Label) as (j & t & _ & Count & At).
  change (List.length (guard_lines byte_context None 8 Write 1)) with 11%nat in *.
  destruct pass.
  - destruct (materialize_store _ _ _ _ _ _ _ _ Fits Position At) as (k & v & Len & Last).
    exists true,k,v. split; [exact Answer|]. split; [lia|exact Last].
  - exists false,j,t. split; [exact Answer|]. split; [lia|exact At].
Qed.

Theorem byte_branch n d w rt hs tick u :
  let form := choose_store n in
  0 <= d < 8 -> well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
  arrives rt hs byte_entry (byte_template form d) (initial w) tick 16 u ->
  exists pass k v, access_decision (argument_result w) = Some pass /\
    (tick < k <= tick + 12)%nat /\
    arrives rt hs byte_entry (byte_template form d) (initial w) k
      (if pass then byte_store_pc form else byte_failure_pc form) v.
Proof.
  intros form Range Layout Poll Seen.
  destruct (byte_guard_site form d Range) as (Here & Label).
  destruct (byte_guard_inputs _ _ _ _ _ _ _ Range Layout Poll Seen) as (Addr & Lower & _).
  pose proof (proj1 (byte_abi _ _ Range _ _ _ Layout Poll _ _ _ Seen)) as Intact.
  refine (branch_to_literal form _ 16 _ _ w _ _ _ _ (store_fits n)
    (store_position form d Range) _ Here Label Seen
    (argument_guard byte_bounds _ _ (or_introl eq_refl) Layout Intact Addr Lower)).
  destruct form; reflexivity.
Qed.

Theorem byte_rejected n d w rt hs reason :
  let form := choose_store n in
  0 <= d < 8 -> well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
  argument_result w = Some (RTrap reason) ->
  forall tick v, ~ arrives rt hs byte_entry (byte_template form d) (initial w) tick
                  (byte_store_pc form) v /\
                 ~ arrives rt hs byte_entry (byte_template form d) (initial w) tick
                  (S (byte_reuse_pc form)) v.
Proof.
  intros form Range Layout Poll Trap tick v. split; intro Seen.
  - destruct (byte_store_inputs n d _ _ _ _ _ Range Layout Poll Seen) as (Address & _ & _ & Pass).
    rewrite Address in Pass. change (argument_result w = Some ok) in Pass. congruence.
  - destruct (byte_load_permission n d _ _ _ _ _ Range Layout Poll Seen) as (_ & Pass & _).
    destruct (byte_load_inputs n d _ _ _ _ _ Range Layout Poll Seen) as (_ & _ & _ & Home & _).
    rewrite Home in Pass. change (argument_result w = Some ok) in Pass. congruence.
Qed.
