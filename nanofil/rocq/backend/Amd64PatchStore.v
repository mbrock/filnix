(** The first store can write its word because the check
    just succeeded. Every later store can reuse that
    permission at its own byte offset. We keep the address
    in R10 and discard the scratch address after each
    write, even when two consecutive stores overlap. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain
  Amd64Checks Amd64Guarded Amd64LoopGuard Amd64AuditGuard Amd64AuditFindGuard
  Amd64AuditOperand Amd64EmitSpan Amd64EmitBounds
  Amd64EmitEnd Amd64Patch Amd64PatchBody Amd64PatchCode Amd64ByteFamily Amd64PatchEntry Amd64EmitLiteral.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.

Definition write_span n := Span RCX (Origin RDX 0) n Write 1.
Definition after_null := grant patch_ready (Nonzero RCX).
Definition between_fields n := Knowledge (patch_words None) [write_span n].
Definition at_field n d :=
  Knowledge (patch_words (Some (Origin RDX d))) [write_span n].

Lemma field_allowed n d width :
  (0 <= d /\ d + width <= n /\ 0 < width)%Z ->
  authorized_rax (at_field n d) width Write.
Proof.
  intro Range. apply (span_interval _ RCX RDX 0 n 1 d width Write);
    [reflexivity|now left|exact Range|reflexivity].
Qed.

Lemma drop_address n d : weaker (at_field n d) (between_fields n) = true.
Proof.
  apply knowledge_order. split; [apply facts_weaken_spec; reflexivity|apply incl_refl].
Qed.

Lemma finish_fields n : weaker (between_fields n) patch_done = true.
Proof. reflexivity. Qed.

(** ## The first word

    The null claim suffices to read the header. The
    payload store needs a new claim, which the checker
    gets from the complete guard ending at this line. *)

Definition first_rows n form := literal_rows after_null (at_field n 0) form.

Lemma first_segment code table pc n form :
  (8 <= n)%Z ->
  fits_store form = true ->
  extends_claims (grant after_null (write_span n))
    (learn patch_bounds_abi code pc patch_cx after_null) ->
  segment patch_bounds_abi code patch_cx table pc after_null
    (store_lines form) (first_rows n form) (Some (between_fields n)).
Proof.
  intros Size Fits [Words Claims].
  eapply segment_weaken; [|apply (drop_address _ 0)].
  apply literal_segment; [exact Fits| |reflexivity|apply field_allowed; lia].
  split; [exact Words|]. intros c [<-|[]]. apply Claims. now left.
Qed.

(** ## Addressing a field

    The generated address adds the displacement to the
    original pointer. The span still starts at the original
    address, so the offset matters when we test coverage. *)

Lemma displacement_ok n f :
  (n <= 2147483647)%Z -> inside n f -> fits_signed S32 (field_off f) = true.
Proof.
  intros Hi Range. pose proof (Amd64PatchFuse.inside_disp _ _ Hi Range) as Fits.
  change ((-2147483648 <=? field_off f) && (field_off f <? 2147483648) = true)%Z.
  rewrite andb_true_iff, Z.leb_le, Z.ltb_lt.
  lia.
Qed.

Lemma field_address code table pc n d :
  fits_signed S32 d = true ->
  segment patch_bounds_abi code patch_cx table pc (between_fields n)
    [address_line HR10 d] [Some (between_fields n)] (Some (at_field n d)).
Proof.
  intro Fits. apply segment_next.
  set (next := propagate (address_op HR10 d) None (between_fields n)).
  eapply explain_less with (full := next).
  - eapply (explain_instruction _ _ _ _ _ _ _ _ _ (decode_home HR10 d Fits)).
    + apply learned_extends.
    + reflexivity.
  - apply knowledge_order. split; [split|apply incl_refl].
    + intros r o Known. destruct r; exact Known.
    + intros offset o Here. exact Here.
Qed.

Definition write_rows pre k sz v :=
  match sz with
  | LongField => literal_rows pre k (choose_store v)
  | _ => [Some pre]
  end.

Definition store_rows k sz v := write_rows k k sz v.

Lemma byte_fits v : immediate_fits S8 (v mod 256) = true.
Proof.
  change ((-128 <=? v mod 256) && (v mod 256 <? 256) = true)%Z.
  rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. pose proof (Z.mod_pos_bound v 256 ltac:(lia)). lia.
Qed.

Lemma half_fits v : immediate_fits S16 (v mod 65536) = true.
Proof.
  change ((-32768 <=? v mod 65536) && (v mod 65536 <? 65536) = true)%Z.
  rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. pose proof (Z.mod_pos_bound v 65536 ltac:(lia)). lia.
Qed.

Lemma int_fits v : immediate_fits S32 ((v + Emit.two31) mod two32 - Emit.two31) = true.
Proof.
  unfold immediate_fits, Emit.two31, two32.
  rewrite andb_true_iff, Z.leb_le, Z.ltb_lt.
  pose proof (Z.mod_pos_bound (v+2147483648) 4294967296 ltac:(lia)).
  change (-2147483648 <= (v + 2147483648) mod 4294967296 - 2147483648 < 4294967296)%Z. lia.
Qed.

Lemma write_after a code cx table pc pre k sz v :
  extends_claims k (learn a code pc cx pre) ->
  known_reg (words k) RDX = None ->
  authorized_rax k (width_bytes (field_width sz)) Write ->
  segment a code cx table pc pre (field_store sz v) (write_rows pre k sz v) (Some k).
Proof.
  intros Learn Scratch Permit. destruct sz.
  - eapply (immediate_segment _ _ _ _ _ _ _ _ S8 (v mod 256)).
    + lazy -[immediate_fits Z.modulo]. now rewrite byte_fits.
    + exact Learn.
    + exact Permit.
  - eapply (immediate_segment _ _ _ _ _ _ _ _ S16 (v mod 65536)).
    + lazy -[immediate_fits Z.modulo]. now rewrite half_fits.
    + exact Learn.
    + exact Permit.
  - eapply (immediate_segment _ _ _ _ _ _ _ _ S32 ((v + Emit.two31) mod two32 - Emit.two31)).
    + lazy -[immediate_fits Emit.two31 two32 Z.add Z.modulo Z.sub]. now rewrite int_fits.
    + exact Learn.
    + exact Permit.
  - apply literal_segment; [apply store_fits|exact Learn|assumption|exact Permit].
Qed.

Lemma write_segment a code cx table pc k sz v :
  known_reg (words k) RDX = None ->
  authorized_rax k (width_bytes (field_width sz)) Write ->
  segment a code cx table pc k (field_store sz v) (store_rows k sz v) (Some k).
Proof. apply write_after, learned_extends. Qed.

Definition field_rows n f :=
  Some (between_fields n) ::
    store_rows (at_field n (field_off f)) (field_kind f) (field_value f).

Theorem field_segment code table pc n f :
  (n <= 2147483647)%Z -> inside n f ->
  segment patch_bounds_abi code patch_cx table pc (between_fields n)
    (field_lines f) (field_rows n f) (Some (between_fields n)).
Proof.
  intros Hi Range. unfold field_lines, field_rows.
  eapply segment_cons; [exact (field_address code table pc n _ (displacement_ok n f Hi Range))|].
  eapply segment_weaken; [|apply drop_address].
  apply write_segment; [reflexivity|]. apply field_allowed.
  destruct Range as [Lo Fits]. split; [exact Lo|]. split; [exact Fits|].
  destruct (field_kind f); reflexivity.
Qed.

(** ## The whole list of stores

    Each field gives back the facts that the next one
    needs. We can chain any number of fields and hand
    the saved registers to the return sequence. *)

Theorem fields_segment code table pc n fs :
  (n <= 2147483647)%Z -> Forall (inside n) fs ->
  segment patch_bounds_abi code patch_cx table pc (between_fields n)
    (flat_map field_lines fs) (flat_map (field_rows n) fs) (Some (between_fields n)).
Proof.
  intros Hi Good. revert pc. induction Good as [|f fs Range Good IH]; intro pc.
  - apply segment_nil.
  - cbn [flat_map]. eapply segment_join; [now apply field_segment|apply IH].
Qed.

Theorem fields_return code table pc n fs :
  (n <= 2147483647)%Z -> Forall (inside n) fs ->
  segment patch_bounds_abi code patch_cx table pc (between_fields n)
    (flat_map field_lines fs ++ patch_exit)
    (flat_map (field_rows n) fs ++ return_rows) None.
Proof.
  intros Hi Good.
  eapply segment_join; [|apply leave_patch].
  eapply segment_weaken; [exact (fields_segment _ _ _ _ _ Hi Good)|apply finish_fields].
Qed.
