(** We prove that every member of the two-block byte
    family passes both checks. The safety table justifies
    the two accesses. The second table follows the store
    and load all the way to the return registers.

    Both tables use the instruction layout chosen by the
    compiler. Neither needs to store the literal itself. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Memory.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Procedure Amd64AuditWorld
  Amd64AuditDecode Amd64AuditABIRun Amd64AuditControl Amd64AuditAt Amd64AllocatedConst
  Amd64Readback Amd64ReadbackCheck Amd64ReadbackRun
  Amd64ByteFamily Amd64ByteCertificate Amd64ByteSource.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Recovering the source constant

    A negative immediate and a full-width move can both
    encode the high bit of the source word. We check the
    low 64 bits after the machine's sign extension. *)

Definition byte_query d := Readback RDX d 27.

Lemma signed_word n : wrap S64 (signed_literal n) = wrap S64 n.
Proof.
  unfold signed_literal. rewrite Z.geb_leb. apply wrap_signed_at.
Qed.

Lemma store_encoding n : encoded_word (store_opcode (choose_store n)) = Some (wrap S64 n).
Proof.
  pose proof (store_fits n) as Fit.
  unfold choose_store, integer_immediate in *. fold (signed_literal n) in *.
  destruct ((_ <=? _) && (_ <=? _)).
  - cbn [store_opcode encoded_word].
    rewrite (proj2 (immediate_quad_bytes _ Fit)), signed_word. reflexivity.
  - cbn [store_opcode encoded_word]. now rewrite signed_word.
Qed.

Lemma byte_literal_at form d :
  fits_store form = true -> 0 <= d < 8 ->
  exists name suffix args,
    nth_error (byte_template form d) 27 = Some (Ins name suffix args) /\
    audit_decode (Ins name suffix args) = Some (store_opcode form).
Proof.
  intros Fits Range. rewrite (store_position form d Range). exact (store_decode form Fits).
Qed.

Definition literal_at q code n :=
  exists name suffix args,
    nth_error code (rb_literal q) = Some (Ins name suffix args) /\
    audit_decode (Ins name suffix args) = Some (store_opcode (choose_store n)).

Lemma literal_word q code n :
  literal_at q code n -> readback_word q code = Some (wrap S64 n).
Proof.
  intros (name & suffix & args & Here & Decode).
  unfold readback_word. rewrite Here, Decode. apply store_encoding.
Qed.

Lemma byte_word n d :
  0 <= d < 8 -> readback_word (byte_query d) (byte_code n d) = Some (wrap S64 n).
Proof.
  intro Range.
  exact (literal_word (byte_query d) (byte_code n d) n (byte_literal_at _ d (store_fits n) Range)).
Qed.

(** ## Supplying the second table

    We generate rows on a representative of the same form.
    The control checker verifies every edge against the real
    code, including branches into the failure handler. *)

Lemma literal_result_checked a code entry cx q n table phases :
  0 <= rb_offset q < 8 ->
  abi_table a code entry cx table = true ->
  literal_at q code n ->
  check_at code entry Waiting phase_eqb (readback_transfer q table) phases
    (rb_literal q) (store_opcode (choose_store n)) = true ->
  check_readback a code entry cx q (wrap S64 n) table phases = true.
Proof.
  intros Range Checked Literal History.
  unfold check_readback. rewrite (literal_word _ _ _ Literal), Z.eqb_refl, Checked.
  destruct Literal as (name & suffix & args & Here & Decode).
  rewrite !andb_true_iff, Z.leb_le, Z.ltb_lt.
  split; [exact (conj eq_refl Range)|]. split; [reflexivity|].
  exact (check_at_sound _ _ _ _ _ _ _ _ _ _ _ Here Decode History).
Qed.

Definition byte_phases form d :=
  let layout := byte_template (representative form) d in
  infer_table 2 layout byte_entry Waiting phase_eqb
    (readback_transfer (byte_query d) (byte_certificate form d)) (fun x _ => x).

Definition byte_history form d :=
  check_at (byte_template form d) byte_entry Waiting phase_eqb
    (readback_transfer (byte_query d) (byte_certificate form d))
    (byte_phases form d) 27 (store_opcode form).

Lemma byte_history_ok form d :
  0 <= d < 8 -> byte_history form d = true.
Proof.
  intro Range. destruct form as [i|i]; each_byte d Range; vm_compute; reflexivity.
Qed.

Definition check_byte_result n d :=
  let form := choose_store n in
  check_readback byte_bounds (byte_code n d) byte_entry byte_context
    (byte_query d) (wrap S64 n) (byte_certificate form d) (byte_phases form d).

Theorem byte_result_checked n d :
  0 <= d < 8 -> check_byte_result n d = true.
Proof.
  intro Range.
  exact (literal_result_checked byte_bounds (byte_template (choose_store n) d)
    byte_entry byte_context (byte_query d) n (byte_certificate (choose_store n) d)
    (byte_phases (choose_store n) d) Range (byte_checked _ d (store_fits n) Range)
    (byte_literal_at _ d (store_fits n) Range) (byte_history_ok _ d Range)).
Qed.

Theorem byte_readback n d :
  0 <= d < 8 ->
  readback_spec byte_bounds (byte_code n d) byte_entry (byte_query d) (wrap S64 n).
Proof.
  intro Range. exact (proj2 (readback_sound _ _ _ _ _ _ _ _ (byte_result_checked n d Range))).
Qed.
