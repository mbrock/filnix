(** We prove that the checker accepts both procedures
    for every literal. The instruction at line 27 has
    the only variable operand. We supply its opcode to
    inference and to the checker, then verify that the
    actual emitted instruction decodes to that opcode. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile
  Amd64Word Amd64Machine Amd64Step Amd64Asm Amd64Compiled
  Amd64AuditWorld Amd64AuditInterface Amd64AuditCompiler Amd64AuditOptimized
  Amd64AuditDecode Amd64AuditClaims Amd64AuditTable Amd64AuditAt
  Amd64ByteFamily Amd64ByteCertificate Amd64FipCheck Amd64FipCompiler
  Amd64FipProfiles Amd64FipDirectory Amd64FipChecked Amd64FipLiteral Amd64FipInferAt.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The profiles and the variable instruction

    We name the two profiles from the output for zero.
    The interface proof shows that these are precisely
    the two entries for every output in the family. *)

Definition literal_profile i :=
  nth i literal_profiles
    (Profile (Interface (CallBounds 0 []) "" (mkCtx "" nm_empty nm_empty 0 0 nm_empty)) false).

Definition setter_profile := literal_profile 0.
Definition reader_profile := literal_profile 1.

Lemma two_profiles : literal_profiles = [setter_profile;reader_profile].
Proof. vm_compute. reflexivity. Qed.

Lemma literal_store_position form :
  nth_error (rows (image (literal_file form))) 27 = hd_error (store_lines form).
Proof. destruct form; vm_compute; reflexivity. Qed.

Lemma literal_store_decode form :
  fits_store form = true ->
  exists name suffix args,
    nth_error (rows (image (literal_file form))) 27 = Some (Ins name suffix args) /\
    audit_decode (Ins name suffix args) = Some (store_opcode form).
Proof.
  intros Fits. rewrite literal_store_position. exact (store_decode form Fits).
Qed.

Definition literal_table form p :=
  let file := literal_file form in
  infer_at (rows (image file)) weaker (profile_step file p) common 4 (profile_name p) starts
    27 (store_opcode form).

Lemma literal_table_exact form p :
  fits_store form = true -> profile_table 4 (literal_file form) p = literal_table form p.
Proof.
  intros Fits. destruct (literal_store_decode _ Fits) as (name & suffix & args & Here & Decode).
  exact (infer_at_exact _ _ _ _ _ _ _ _ _ _ _ _ Here Decode).
Qed.

(** ## Checking all rows

    The setter's table includes the store. The reader
    starts in its own entry and never branches into the
    setter. Its ordinary row checker can skip line 27. *)

Lemma both_tables form :
  check_at (rows (image (literal_file form))) (profile_name setter_profile) starts weaker
    (profile_step (literal_file form) setter_profile) (literal_table form setter_profile)
    27 (store_opcode form) = true /\
  check_control (rows (image (literal_file form))) (profile_name reader_profile) starts weaker
    (profile_step (literal_file form) reader_profile) (literal_table form reader_profile) = true.
Proof. destruct form; vm_compute; now split. Qed.

Lemma literal_controls form :
  fits_store form = true ->
  profile_control 4 (literal_file form) setter_profile = true /\
  profile_control 4 (literal_file form) reader_profile = true.
Proof.
  intros Fits. unfold profile_control.
  rewrite !literal_table_exact by exact Fits.
  destruct (both_tables form) as [Setter Reader].
  split; [|exact Reader].
  destruct (literal_store_decode _ Fits) as (name & suffix & args & Here & Decode).
  exact (check_at_sound _ _ _ _ _ _ _ _ _ _ _ Here Decode Setter).
Qed.

Theorem literal_checked form :
  fits_store form = true -> checked_profiles 4 72 (literal_file form) = true.
Proof.
  intro Fits. destruct (literal_controls _ Fits) as [Setter Reader].
  unfold checked_profiles. rewrite andb_true_iff, forallb_forall. split.
  - destruct form; vm_compute; reflexivity.
  - change (forall p, In p literal_profiles -> check_profile 4 72 (literal_file form) p = true).
    rewrite two_profiles. intros p [<-|[<-|[]]]; unfold check_profile; cbv zeta.
    + rewrite Setter. vm_compute. reflexivity.
    + rewrite Reader. vm_compute. reflexivity.
Qed.

(** ## Acceptance for every source literal

    The result includes the final IR and the exact output
    pieces. An actual run of the optional checker succeeds.
    The client needs no table or other evidence as input. *)

Lemma literal_audit n :
  audit_profiles 4 72 (literal_ir n) (literal_output (choose_store n)) =
    Some (literal_file (choose_store n)).
Proof.
  unfold audit_profiles. cbv zeta. rewrite literal_interfaces.
  fold (literal_file (choose_store n)). rewrite (literal_checked _ (store_fits n)).
  destruct (choose_store n); vm_compute; reflexivity.
Qed.

Theorem literal_compile n :
  rooted_compile false 4 72 CMCombined (literal_source n) =
    Some (literal_ir n,literal_output (choose_store n),literal_file (choose_store n)).
Proof.
  unfold rooted_compile. change (allocate_ir false CMCombined (literal_source n))
    with (compile_allocated_checks CMCombined (literal_source n)).
  rewrite literal_pieces, literal_emission. cbn [final_ir]. rewrite literal_final, literal_audit.
  reflexivity.
Qed.
