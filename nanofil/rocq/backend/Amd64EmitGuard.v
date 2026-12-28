(** The checker learns a permission on the first instruction
    after the last branch of a bounds check. We derive the
    permission from the actual guard in the listing and the
    origins of its two operands. No earlier span is required.

    We start with the full check for an unaligned word store.
    A later access can reuse the permission if its address
    still denotes the checked word. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate Memory.
From Backend Require Import Asm Plan Abi Layout Emit Regs Text Amd64Machine Amd64Flow
  Amd64ProcedureLoop Amd64AuditDecode Amd64AuditClaims Amd64AuditTable
  Amd64AuditABIRun Amd64AuditInterface Amd64AuditSafety
  Amd64Survives Amd64StaticUsesLines Amd64EmitLinear Amd64EmitStable
  Amd64Word Amd64AllocatedHome Amd64EmitReuse Amd64AuditState Amd64AuditWorld
  Amd64AuditAccess Amd64AuditPermit Amd64AuditSpans Amd64AuditFindGuard Amd64AuditCheck
  Amd64Memory Amd64Step Amd64AuditABI Amd64AuditRun Amd64AuditDirect Amd64AuditRegisters
  Amd64Guarded Amd64AuditGuard Amd64AuditLines Amd64EmitPath.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition write_guard := GuardTest None 8 Write 1.

Lemma guard_distinct code pc cx :
  guard_before code pc cx write_guard = true ->
  nonzero_before code pc = false.
Proof.
  rewrite guard_before_spec. intros (_ & start & End & Here).
  destruct (nonzero_before code pc) eqn:Test; [|reflexivity].
  apply nonzero_before_spec in Test as (i & target & Size & Other).
  change (pc = start + 11) in End. change (pc = i + 2) in Size.
  assert (Same : start + 10 = i + 1) by lia.
  specialize (Here 10 _ eq_refl). specialize (Other 1 _ eq_refl).
  rewrite Same, Other in Here. discriminate.
Qed.

Lemma learned_write a code pc cx k root start :
  guard_before code pc cx write_guard = true ->
  supplied a root = true ->
  known_reg (words k) RCX = Some (Origin root 0) ->
  known_reg (words k) RAX = Some start ->
  In (Span root start 8 Write 1) (claims (learn a code pc cx k)).
Proof.
  intros Guard Supplied Lower Address.
  pose proof (find_full_guard _ _ _ _ _ _ Guard) as Found.
  unfold learn. rewrite Lower, Supplied, (guard_distinct _ _ _ Guard), Found, Address.
  change (In (Span root start 8 Write 1) (claims (add_claim k (Span root start 8 Write 1)))).
  unfold add_claim. destruct (knows _ _) eqn:Known; [now apply knows_spec|now left].
Qed.


Lemma span_word k root start src off need :
  In (Span root start 8 Write 1) (claims k) ->
  offset_origin (known_reg (words k) (home_register src)) off = Some start ->
  covers_word k src off need.
Proof.
  intros Member At. exists start. split; [exact At|].
  exists (Span root start 8 Write 1). split; [exact Member|].
  destruct start as [r d]. cbn [covers]. rewrite gpr_eqb_refl, !Z.leb_refl.
  rewrite Z.sub_diag. now destruct need.
Qed.

Theorem guard_covers_word a code pc cx k root start src off need :
  guard_before code pc cx write_guard = true ->
  supplied a root = true ->
  known_reg (words k) RCX = Some (Origin root 0) ->
  known_reg (words k) RAX = Some start ->
  offset_origin (known_reg (words k) (home_register src)) off = Some start ->
  covers_word (learn a code pc cx k) src off need.
Proof.
  intros Guard Supplied Lower Address At.
  apply (span_word _ root start); [exact (learned_write _ _ _ _ _ _ _ Guard Supplied Lower Address)|].
  now rewrite (proj1 (learning_preserves _ _ _ _ _)).
Qed.

(** ## Reusing the checked word

    Each site gives the address and the allocator's choice
    of registers. We track the exact facts left by both
    instructions. Only a later use of the pointer requires
    another proof of its location. *)

Definition word_post a code cx pc k src off need home :=
  after_data a code cx pc (after_address a code cx pc k src off) need home.

Section Sequence.
Context (a : call_bounds) (code : list line) (cx : ctx) (rc : rctx) (start : origin).

Inductive uses_word : nat -> knowledge -> list einst -> knowledge -> Prop :=
| WordsDone pc k : uses_word pc k [] k
| WordsNext pc k i need p off value src home rest post :
    nm_find p (rc_reg rc) = Some src ->
    nm_find value (rc_reg rc) = Some home ->
    fits_signed S32 off = true ->
    offset_origin (known_reg (words k) (home_register src)) off = Some start ->
    uses_word (pc+2) (word_post a code cx pc k src off need home) rest post ->
    uses_word pc k (word_site i need p off value :: rest) post.

Lemma checked_words b root pc k eis post :
  uses_word pc k eis post ->
  In (Span root start 8 Write 1) (claims k) ->
  exists rows, path_rows (abi_transfer a code cx) pc k
    (flat_map (reinst_lines rc b) eis) = Some (rows,[],post).
Proof.
  intro Sites. induction Sites as [pc k|pc k i need p off value src home rest post Ptr Val Fits At Tail IH];
    intro Have.
  - exists []. reflexivity.
  - pose proof (span_word _ _ _ _ _ need Have At) as Covered.
    pose proof (certify_word a code cx rc b i need p off value src home pc k Ptr Val Fits Covered)
      as One.
    assert (Kept : In (Span root start 8 Write 1)
      (claims (word_post a code cx pc k src off need home))).
    { unfold word_post, after_data. cbn [propagate claims].
      apply (proj2 (learning_preserves _ _ _ _ _)).
      unfold after_address. cbn [propagate claims].
      exact (proj2 (learning_preserves _ _ _ _ _) _ Have). }
    destruct (IH Kept) as (rows & More).
    exists (word_rows a code cx pc k src off ++ rows). cbn [flat_map].
    eapply (path_append _ _ _ _ _ [] _ _ _ [] _).
    + exact (straight_path _ _ _ _ _ _ One).
    + now rewrite (selected_word _ _ _ _ _ _ _ _ _ Ptr Val).
Qed.
End Sequence.


(** ## The first store and its continuation

    The store can take its value from a register or an
    immediate. Its transfer learns the span and leaves it
    available across the label of the next block. *)

Definition store_op (value : gpr + Z) :=
  match value with
  | inl r => Ordinary (IStore S64 r (mkAddress RAX 0))
  | inr n => Immediate S64 n (mkAddress RAX 0)
  end.

Definition stored a code pc cx k value :=
  propagate (store_op value) None (learn a code pc cx k).

Lemma checked_store a code pc cx k root start value :
  guard_before code pc cx write_guard = true ->
  supplied a root = true ->
  known_reg (words k) RCX = Some (Origin root 0) ->
  known_reg (words k) RAX = Some start ->
  abi_transfer a code cx pc k (store_op value) = Some (stored a code pc cx k value).
Proof.
  intros Guard Supplied Lower Address.
  pose proof (learned_write _ _ _ _ _ _ _ Guard Supplied Lower Address) as Have.
  set (next := learn a code pc cx k) in *.
  assert (OriginAt : address_origin (words next) (mkAddress RAX 0) = Some start).
  { change (offset_origin (known_reg (words next) RAX) 0 = Some start).
    unfold next. now rewrite offset_zero, (proj1 (learning_preserves _ _ _ _ _)). }
  assert (Covered : existsb (covers start 8 Write 1) (claims next) = true).
  { apply existsb_exists. exists (Span root start 8 Write 1). split; [exact Have|].
    destruct start. cbn [covers]. now rewrite gpr_eqb_refl, !Z.leb_refl, Z.sub_diag. }
  assert (Permit : permission a next (store_op value) = Some None).
  { enough (Ok :
      (match address_origin (words next) (mkAddress RAX 0) with
       | Some p => allow_origin a next Payload p 8 Write 1
       | None => None end = Some None)).
    { destruct value; exact Ok. }
    rewrite OriginAt. destruct start. cbn [allow_origin]. now rewrite Covered. }
  unfold abi_transfer, with_saves, audit_transfer, check_permission. fold next.
  destruct value; rewrite Permit; reflexivity.
Qed.


Theorem guard_then_words a code pc cx k root start value rc b eis post name suffix args :
  guard_before code pc cx write_guard = true ->
  supplied a root = true ->
  known_reg (words k) RCX = Some (Origin root 0) ->
  known_reg (words k) RAX = Some start ->
  audit_decode (Ins name suffix args) = Some (store_op value) ->
  uses_word a code cx rc start (S (S pc)) (stored a code pc cx k value) eis post ->
  exists rows, path_rows (abi_transfer a code cx) pc k
    (Ins name suffix args :: label (block_label (rc_cx rc) b) ::
      reinsts_lines_acc rc b eis []) = Some (rows,[],post).
Proof.
  intros Guard Supplied Lower Address Decode Sites.
  pose proof (learned_write _ _ _ _ _ _ _ Guard Supplied Lower Address) as Have.
  destruct (checked_words _ _ _ _ _ b root _ _ _ _ Sites Have) as (rows & Body).
  exists (Some k :: Some (stored a code pc cx k value) :: rows).
  rewrite Amd64Survives.instruction_lines.
  assert (First : advance (abi_transfer a code cx) pc k (Ins name suffix args) =
      Some (stored a code pc cx k value,[])).
  { unfold advance, line_transfer. rewrite Decode, (checked_store _ _ _ _ _ _ _ _ Guard Supplied Lower Address).
    destruct value; reflexivity. }
  cbn [path_rows]. rewrite First. cbn [advance line_transfer label path_rows rev app]. rewrite Body. reflexivity.
Qed.
