(** The word rule asks the compiler for registers, an
    encodable displacement and a permission. We discharge
    the register conditions from the computed allocation.
    Validation supplies the interval for each load and store.
    The emitted guard supplies the permission. *)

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
  Amd64EmitEnd Amd64Patch Amd64PatchBody Amd64PatchCode Amd64ByteFamily Amd64PatchEntry Amd64EmitLiteral Amd64PatchStore
  Amd64EmitPair Amd64EmitWords Amd64EmitWordStep Amd64EmitWordRun
  Amd64WordMoves Amd64MovesFuse Amd64MovesPlan Amd64MovesBlocks Amd64MovesCode
  Amd64PatchPath.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.


Lemma move_covered n m :
  fits_move n m ->
  covers_word (between_fields n) HR10 (displacement m) (direction m).
Proof.
  intros [Lo Hi]. exists (Origin RDX (displacement m)).
  split; [reflexivity|]. exists (write_span n). split; [now left|].
  cbn [write_span covers]. rewrite !Z.mod_1_r.
  destruct (direction m); rewrite !andb_true_iff, !Z.leb_le; intuition lia.
Qed.

Lemma move_supported sy n i m :
  (n <= 2147483647)%Z ->
  fits_move n m ->
  supported_word (move_rc sy false) (between_fields n)
    (word_site i (direction m) (TAtom "p") (displacement m) (TAtom "y")).
Proof.
  intros Size Good. eapply SupportedWord with (src := HR10) (home := HR11).
  - reflexivity.
  - reflexivity.
  - pose proof (move_disp _ _ Size Good) as Fits.
    change ((-2147483648 <=? displacement m) && (displacement m <? 2147483648) = true)%Z.
    rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. lia.
  - now apply move_covered.
  - split; [reflexivity|intro; reflexivity].
Qed.

Lemma all_supported sy n i ms :
  (n <= 2147483647)%Z ->
  Forall (fits_move n) ms ->
  Forall (supported_word (move_rc sy false) (between_fields n)) (move_sites_at i ms).
Proof.
  intros Size Good. revert i. induction Good; intro i; constructor.
  - now apply move_supported.
  - apply IHGood.
Qed.

Lemma grant_moves n :
  weaker (grant after_null (write_span n)) (between_fields n) = true.
Proof.
  apply knowledge_order. split.
  - apply facts_weaken_spec. reflexivity.
  - intros c [<-|[]]. now left.
Qed.

Definition move_rows n pre m := step_rows pre (between_fields n) HR10 (displacement m).

Fixpoint move_steps n pre ms :=
  match ms with
  | [] => []
  | m :: rest =>
    move_rows n pre m ++ move_steps n (between_fields n) rest
  end.

Lemma explain_moves sy n i pre ms :
  explain_steps (move_rc sy false) pre (between_fields n) (move_sites_at i ms) =
    Some (move_steps n pre ms).
Proof.
  revert i pre. induction ms as [|[[] z] ms IH]; intros i pre; [reflexivity| |].
  all: cbn [move_sites_at explain_steps]; rewrite IH; reflexivity.
Qed.

Lemma steps_size n pre ms :
  List.length (move_steps n pre ms) = List.length (flat_map move_lines ms).
Proof.
  revert pre. induction ms as [|m ms IH]; intro pre; [reflexivity|].
  cbn [move_steps flat_map]. rewrite !length_app, IH. reflexivity.
Qed.

(** ## Establishing the span

    The incoming row knows an address and a capability.
    The guard checks the capability, reads the header and
    branches to the handler on failure. Only the success
    path can enter the sequence of moves. *)

Theorem guarded_moves sy code table pc n s d ms :
  valid (move_module n s d ms) = Some true -> (n <= 2147483647)%Z ->
  placed code pc (access_check patch_cx (patch_kind n)) ->
  checked_edge weaker table patch_ready (label_pc code (patch_failure n)) = true ->
  let eis := move_sites_at 1 (moves s d ms) in
  let rc := move_rc sy false in
  Forall (supported_word rc (between_fields n)) eis /\
  segment patch_bounds_abi code patch_cx table pc patch_ready
    (access_check patch_cx (patch_kind n) ++ flat_map move_lines (moves s d ms))
    (full_rows patch_ready RCX patch_cx (patch_kind n) ++ move_steps n after_null (moves s d ms))
    (Some (between_fields n)).
Proof.
  intros Valid Size Here Failure eis rc.
  destruct (moves_bounded _ _ _ _ Valid) as [Lo Good].
  assert (Ready : supported_check n 1) by (split; [lia|now left]).
  pose proof (all_supported sy _ 1 _ Size Good) as Supported. split; [exact Supported|].
  destruct (guard_with_words patch_bounds_abi code patch_cx table pc patch_ready
    RCX (Origin RDX 0) n Write 1 rc (TAtom "entry") (between_fields n) eis
    Ready eq_refl eq_refl eq_refl eq_refl Here Failure (grant_moves n)
    ltac:(discriminate) Supported) as (rows & Printed & Check).
  unfold rc, eis in Printed, Check.
  rewrite explain_moves in Printed. injection Printed as <-.
  rewrite emit_moves in Check. exact Check.
Qed.
