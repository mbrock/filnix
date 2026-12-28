(** We recognize the compiler's address calculation and
    byte load as a single operation. The checker asks
    whether an earlier [[check]] covered the byte at the
    displacement from [%r10]. The proof justifies the
    access through [%rax] in the actual instruction stream.

    A label can separate the two instructions. In that case
    we still require every visit to the load to have passed
    through the address calculation. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64LoopGuard Amd64AuditLines
  Amd64AuditWorld Amd64AuditState Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditCheck Amd64AuditTable
  Amd64SequencePath Amd64SequenceLine Amd64SequenceAudit.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The transfer at the boundary

    The destination register loses its old value. The
    address stays in [%rax], and we keep the earlier
    permissions. We compute this result directly from
    the facts at the start of the sequence. *)

Definition byte_address d := ins "lea" "q" [mem d "r10";reg "rax"].
Definition byte_read := ins "movzb" "l" [mem 0 "rax";reg "r10d"].
Definition byte_body d mark :=
  byte_address d :: match mark with
  | None => [byte_read]
  | Some name => [label name;byte_read]
  end.

Definition byte_origin pre d := offset_origin (known_reg (words pre) R10) d.

Definition byte_covered pre d :=
  match byte_origin pre d with
  | Some start => existsb (covers start 1 Read 1) (claims pre)
  | None => false
  end.

Definition byte_result pre d :=
  Knowledge (forget (remember_reg (words pre) RAX (byte_origin pre d)) [R10]) (claims pre).

Definition summarize_byte code pc d mark pre :=
  let body := byte_body d mark in
  if fits_signed S32 d && instructions_at code pc body && byte_covered pre d
  then Some (straight pc (List.length body) (byte_result pre d))
  else None.

(** ## What happens at the load

    The address calculation does not touch memory. Its
    result makes the earlier range fact apply to a byte at
    displacement zero from [%rax]. We establish permission
    before asking the machine for a successor. *)

Local Definition compute_address d := Lea (mkAddress R10 d) RAX.
Local Definition read_byte := Ordinary (ILoadExt false S8 S32 (mkAddress RAX 0) R10).

Lemma decode_address d :
  fits_signed S32 d = true -> audit_decode (byte_address d) = Some (compute_address d).
Proof.
  intro Fits.
  change ((match (if fits_signed S32 d then Some (mkAddress R10 d) else None) with
    | Some a => Some (Lea a RAX) | None => None end) = Some (compute_address d)).
  now rewrite Fits.
Qed.

Lemma byte_permitted a pre d :
  byte_covered pre d = true ->
  permission a (propagate (compute_address d) None pre) read_byte = Some None.
Proof.
  change (byte_covered pre d = true ->
    match offset_origin (byte_origin pre d) 0 with
    | Some start => allow_origin a (propagate (compute_address d) None pre)
        Payload start 1 Read 1
    | None => None
    end = Some None).
  rewrite offset_zero. unfold byte_covered.
  destruct (byte_origin pre d) as [[r off]|]; [|discriminate].
  intro Covered. apply direct_span in Covered. cbn [allow_origin propagate claims]. now rewrite Covered.
Qed.

Local Lemma address_valid a w rt hs entry code pc pre d :
  well_placed a w -> poll_contract a w rt ->
  fits_signed S32 d = true -> nth_error code pc = Some (byte_address d) ->
  explains rt hs entry code (initial w) (holds_all a w) (safe_at a w rt hs code) pc pre
    (straight pc 1 (propagate (compute_address d) None pre)).
Proof.
  intros Layout Contract Fits At. rewrite <- (straight_line code).
  exact (explains_permitted a w rt hs entry code pc pre "lea" (Some "q")
    [mem d "r10";reg "rax"] (compute_address d) None
    Layout Contract At (decode_address d Fits) eq_refl).
Qed.

Local Lemma load_valid a w rt hs entry code pc pre d :
  well_placed a w -> poll_contract a w rt ->
  byte_covered pre d = true -> nth_error code pc = Some byte_read ->
  explains rt hs entry code (initial w) (holds_all a w) (safe_at a w rt hs code)
    pc (propagate (compute_address d) None pre) (straight pc 1 (byte_result pre d)).
Proof.
  intros Layout Contract Covered At. rewrite <- (straight_line code).
  exact (explains_permitted a w rt hs entry code pc (propagate (compute_address d) None pre)
    "movzb" (Some "l") [mem 0 "rax";reg "r10d"] read_byte None
    Layout Contract At eq_refl (byte_permitted _ _ _ Covered)).
Qed.

(** ## The whole sequence

    The intermediate state appears only in the proof.
    When a label intervenes it preserves that state and
    consumes no machine step. Both forms have a single
    exit to the line after the load. *)

Theorem summarize_byte_sound a w rt hs entry code pc d mark pre span :
  well_placed a w -> poll_contract a w rt ->
  summarize_byte code pc d mark pre = Some span ->
  explains rt hs entry code (initial w) (holds_all a w) (safe_at a w rt hs code)
    pc pre span.
Proof.
  intros Layout Contract. unfold summarize_byte.
  destruct (_ && _) eqn:Test; [|discriminate]. intro Accepted. injection Accepted as <-.
  rewrite !andb_true_iff, instructions_at_spec in Test.
  destruct Test as [[Fits Here] Covered].
  pose proof (Here 0 (byte_address d) eq_refl) as At. rewrite Nat.add_0_r in At.
  pose proof (address_valid a w rt hs entry code pc pre d Layout Contract Fits At) as First.
  destruct mark as [name|].
  - apply straight_then with (n := 1) (m := 1 + 1)
      (middle := propagate (compute_address d) None pre); [lia|lia|exact First|].
    apply straight_then with (n := 1) (m := 1)
      (middle := propagate (compute_address d) None pre); [lia|lia| |].
    + rewrite <- (straight_line code). apply explains_label with (name := name).
      * exact (Here 1 (label name) eq_refl).
      * intros n v _ Known. split; [exact (proj1 Known)|].
        intros op suffix args Line. rewrite (Here 1 (label name) eq_refl) in Line.
        discriminate.
    + rewrite <- Nat.add_assoc. exact (load_valid a w rt hs entry code _ pre d
        Layout Contract Covered (Here 2 byte_read eq_refl)).
  - apply straight_then with (n := 1) (m := 1)
      (middle := propagate (compute_address d) None pre); [lia|lia|exact First|].
    exact (load_valid a w rt hs entry code _ pre d
      Layout Contract Covered (Here 1 byte_read eq_refl)).
Qed.
