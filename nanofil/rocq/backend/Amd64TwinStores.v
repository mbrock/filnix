(** The first two stores have their own guards. After
    they succeed, each later store can select either
    interval by putting the corresponding address in
    RAX. The audit keeps both permissions until the
    function returns. *)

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
  Amd64EmitPair Amd64PatchPath Amd64EmitBuffer Amd64OverlayCode Amd64OverlayTable Amd64EmitHalf
  Amd64Overlay Amd64TwinWords Amd64TwinValid Amd64TwinLayout Amd64TwinBody Amd64TwinCode
  Amd64TwinEntry Amd64TwinDistance Amd64EmitGuardStore Amd64AllocatedHome.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.


Definition checked_write side n x :=
  guarded_store_lines patch_cx side n 1 LongField x.

Definition initial_rows form n x :=
  guarded_store_rows (before_first form) RCX (Origin RDX 0) patch_cx None n 1 LongField x.

Definition second_rows form d n m side y :=
  guarded_store_rows (before_second form d n) RCX (Origin RDX d) patch_cx side m 1 LongField y.

Lemma first_write form n x code table pc :
  (8 <= n <= 2147483647)%Z ->
  checked_edge weaker table (on_failure form) (label_pc code (patch_failure n)) = true ->
  segment (twin_bounds form) code patch_cx table pc (before_first form)
    (checked_write None n x) (initial_rows form n x) (Some (first_pass form n)).
Proof.
  intros Range Handler. apply guarded_store.
  - split; [lia|now left].
  - exact (proj1 Range).
  - now destruct form.
  - now destruct form as [| |[]].
  - now destruct form as [| |[]].
  - now destruct form as [| |[]].
  - reflexivity.
  - exact (stronger_edge _ _ _ _ (first_to_handler form) Handler).
Qed.

Lemma second_write form d n m side y code table pc :
  (8 <= m <= 2147483647)%Z ->
  justifies (before_second form d n) RCX (Origin RDX d) (GuardTest side m Write 1) = true ->
  checked_edge weaker table (on_failure form) (label_pc code (patch_failure m)) = true ->
  segment (twin_bounds form) code patch_cx table pc (before_second form d n)
    (checked_write side m y) (second_rows form d n m side y) (Some (both_ranges form d n m None)).
Proof.
  intros Range Prior Handler.
  eapply segment_weaken; [|exact (forget_rax form d n m (input_at d))].
  apply (guarded_store (twin_bounds form) code patch_cx table pc
    (before_second form d n) RCX RDX d side m 1 LongField y).
  - split; [lia|now left].
  - exact (proj1 Range).
  - now destruct form.
  - now destruct form as [| |[]].
  - now destruct form as [| |[]].
  - now destruct form as [| |[]].
  - exact Prior.
  - exact (stronger_edge _ _ _ _ (second_to_handler form d n) Handler).
Qed.


(** ## Choosing either word

    The live registers identify which checked addresses
    can still appear in the tail. Reading the chosen
    register at offset zero puts the same address into
    the scratch register. *)

Definition at_destination form d n m to :=
  both_ranges form d n m (input_at (delta d to)).

Lemma retained_address form d n m to :
  retained form to ->
  known_reg (words (both_ranges form d n m None)) (home_register (address_home form to)) =
    input_at (delta d to).
Proof. destruct form as [| |[]],to; intros Kept; try discriminate Kept; reflexivity. Qed.

Lemma select_word form d n m to code table pc :
  retained form to ->
  let k := both_ranges form d n m None in
  segment (twin_bounds form) code patch_cx table pc k
    [address_line (address_home form to) 0] [Some k] (Some (at_destination form d n m to)).
Proof.
  intros Kept k. apply segment_next.
  set (next := propagate (address_op (address_home form to) 0) None k).
  eapply explain_less with (full := next).
  - eapply (explain_instruction _ _ _ _ _ _ _ _ _
      (decode_home (address_home form to) 0 eq_refl)).
    + apply learned_extends.
    + reflexivity.
  - apply knowledge_order. split; [split|apply incl_refl].
    + intros r o Known. destruct r.
      change (offset_origin (known_reg (words (both_ranges form d n m None))
        (home_register (address_home form to))) 0 = Some o).
      rewrite (retained_address _ _ _ _ _ Kept). cbn [input_at offset_origin].
      rewrite Z.add_0_r. now destruct form as [| |[]].
      all: destruct form as [| |[]]; exact Known.
    + now destruct form as [| |[]].
Qed.

Lemma selected_word_authorized form d n m to :
  (8 <= n)%Z -> (8 <= m)%Z ->
  authorized_rax (at_destination form d n m to) 8 Write.
Proof.
  intros First Second.
  apply (span_interval _ RCX RDX (delta d to)
    (match to with Base => n | Derived => m end) 1 (delta d to) 8 Write).
  - now destruct form as [| |[]].
  - destruct to; [right; now left|now left].
  - destruct to; lia.
  - reflexivity.
Qed.


Definition selected_rows form d n m (w : write_to) :=
  Some (both_ranges form d n m None) ::
    store_rows (at_destination form d n m (fst w)) LongField (snd w).

Lemma selected_store form d n m w code table pc :
  (8 <= n)%Z -> (8 <= m)%Z ->
  retained_store form w ->
  let k := both_ranges form d n m None in
  segment (twin_bounds form) code patch_cx table pc k (twin_lines form w)
    (selected_rows form d n m w) (Some k).
Proof.
  intros First Second Kept k. unfold twin_lines, selected_rows.
  eapply segment_cons; [exact (select_word form d n m _ _ _ _ Kept)|].
  eapply segment_weaken; [|exact (forget_rax form d n m (input_at (delta d (fst w))))].
  change (store_lines (choose_store (snd w))) with (field_store LongField (snd w)).
  apply write_segment; [now destruct form as [| |[]]|now apply selected_word_authorized].
Qed.

Lemma selected_stores form d n m ws code table pc :
  (8 <= n)%Z -> (8 <= m)%Z ->
  Forall (retained_store form) ws ->
  let k := both_ranges form d n m None in
  segment (twin_bounds form) code patch_cx table pc k (flat_map (twin_lines form) ws)
    (flat_map (selected_rows form d n m) ws) (Some k).
Proof.
  intros First Second Kept. revert pc. induction Kept as [|w ws Here Kept IH]; intros pc k.
  - apply segment_nil.
  - cbn [flat_map]. eapply segment_join; [exact (selected_store _ _ _ _ _ _ _ _ First Second Here)|apply IH].
Qed.

Theorem stores_then_return form d n m ws code table pc :
  (8 <= n)%Z -> (8 <= m)%Z ->
  Forall (retained_store form) ws ->
  segment (twin_bounds form) code patch_cx table pc (both_ranges form d n m None)
    (flat_map (twin_lines form) ws ++ patch_exit)
    (flat_map (selected_rows form d n m) ws ++ twin_return_rows form) None.
Proof.
  intros First Second Kept. eapply segment_join; [|apply twin_leave].
  eapply segment_weaken; [exact (selected_stores _ _ _ _ _ _ _ _ First Second Kept)|apply both_done].
Qed.
