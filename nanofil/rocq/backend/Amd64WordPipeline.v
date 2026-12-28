(** We connect the native theorem to the check
    optimizer. The instruction test reads the IR
    after the last optimization. The proof allows
    any check mode and requires no knowledge of the
    allocation or assembly when applying the test. *)

From Stdlib Require Import List Bool.
From Nanofil Require Import Syntax Validate.
From Nanofil Require Transport ValidFast.
From Backend Require Import Regs Checks Compile Amd64Compiled
  Amd64AuditCompiler Amd64AuditInterface Amd64AuditSafety
  Amd64EmitGlobals Amd64WordRecognize Amd64WordDecide Amd64WordTotal
  Amd64WordModule Amd64WordFile.
From Backend Require Pizlonate PizlonateEvidenceProof PizlonateProof ChecksProof.

(** ## Testing the final IR

    A module may contain data and aliases along
    with its functions. We check the global names
    and inspect the instructions of every function
    before requesting a plan. *)

Definition encodable_item it :=
  match it with
  | IFunc f => encodable_word f
  | _ => true
  end.

Definition word_file_test md := forallb encodable_item md && clear_globals md.

Theorem word_file_test_spec md : word_file_test md = true <-> word_file md.
Proof.
  unfold word_file_test, word_file, encodable_module.
  rewrite andb_true_iff. apply and_iff_compat_r. apply reflect_list.
  intros [f| | |]; try easy. apply encodable_word_spec.
Qed.

Definition file_safety md outputs :=
  forall f, In (IFunc f) md ->
  let sy := Abi.module_symbols md in
  exists spec, function_interface sy f = Some spec /\
    safe_entry sy f spec (output_lines outputs).

Theorem accepted_file mode source ps md :
  compilation mode source ps -> final_module mode source = Some md ->
  word_file_test md = true ->
  exists outputs, force_pieces ps = Some outputs /\ file_safety md outputs.
Proof.
  intros Build Final Test.
  assert (Made : cc_allocated_checks mode source = Pieces ps).
  { destruct Build as [Build|Build]; [now apply allocated_entry|exact Build]. }
  destruct (allocated_valid _ _ _ Made) as (out & Found & Valid & ->).
  rewrite Final in Found. injection Found as <-.
  exact (word_file_safe md Valid (proj1 (word_file_test_spec _) Test)).
Qed.

(** ## Starting before pizlonation

    From a well-formed unchecked input and a
    successful transformation to final IR, the
    existing proofs supply the two validator
    verdicts. The next theorem uses those verdicts
    to discharge all checks of the compiler driver. *)

Lemma driver_pieces mode source md :
  PizlonateEvidenceProof.valid_unchecked_module source ->
  checked_final mode source = Some md ->
  valid md = Some true /\
  checked_lines_allocated_checks mode source = Pieces (module_code_allocated md).
Proof.
  intros Input Final. unfold checked_final in Final.
  destruct (Pizlonate.pizlonate_module source) as [checked|] eqn:Run; [|discriminate].
  destruct (Transport.decode_module checked) as [initial|] eqn:Decoded; [|discriminate].
  injection Final as <-.
  destruct (PizlonateProof.pizlonate_module_valid _ _ Input Run) as (out & Found & Valid).
  rewrite Decoded in Found. injection Found as <-.
  pose proof (ChecksProof.checks_module_preserves_valid mode _ Valid
    (PizlonateProof.pizlonate_module_fresh_checks _ _ _ Input Run Decoded)
    (PizlonateProof.pizlonate_module_unstaged_checks _ _ _ Input Run Decoded)
    (PizlonateProof.pizlonate_module_unique_proofs _ _ _ Input Run Decoded)) as Optimized.
  split; [exact Optimized|].
  unfold checked_lines_allocated_checks. rewrite ChecksProof.checked_code_eq.
  unfold checked_code_with. rewrite Run, Decoded, ValidFast.valid_fast_eq, Valid.
  destruct mode; cbn beta iota zeta; try reflexivity.
  all: rewrite ValidFast.valid_fast_eq, Optimized; reflexivity.
Qed.

Theorem unchecked_file_safe mode source md :
  PizlonateEvidenceProof.valid_unchecked_module source ->
  checked_final mode source = Some md -> word_file_test md = true ->
  valid md = Some true /\
  checked_lines_allocated_checks mode source = Pieces (module_code_allocated md) /\
  exists outputs, force_pieces (module_code_allocated md) = Some outputs /\
    file_safety md outputs.
Proof.
  intros Input Final Test. destruct (driver_pieces _ _ _ Input Final) as (Valid & Made).
  split; [exact Valid|]. split; [exact Made|].
  exact (word_file_safe md Valid (proj1 (word_file_test_spec _) Test)).
Qed.
