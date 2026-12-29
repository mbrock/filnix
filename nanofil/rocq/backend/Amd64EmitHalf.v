(** The compiler can omit one part of a bounds check
    when an earlier access already established it. We
    use the earlier interval twice. It permits the header
    reads and supplies the omitted inequality. The new
    interval then covers the following memory operation. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate Values Memory.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain
  Amd64Checks Amd64Guarded Amd64LoopGuard Amd64AuditGuard Amd64AuditFindGuard
  Amd64AuditOperand Amd64EmitSpan Amd64EmitBounds.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.


Lemma known_from_interval k root start n r al :
  In (Span root start n r al) (claims k) ->
  known_root (claims k) root = true.
Proof.
  intro Known. apply existsb_exists. exists (Span root start n r al).
  split; [assumption|apply gpr_eqb_refl].
Qed.

Lemma prior_justifies k root r d i n old rights alignment side need al :
  In (Span root (Origin r i) old rights alignment) (claims k) ->
  half_known side 0 n (d-i) 0 old = true ->
  justifies k root (Origin r d) (GuardTest (Some side) n need al) = true.
Proof.
  intros Prior Known. apply existsb_exists.
  exists (Span root (Origin r i) old rights alignment).
  split; [exact Prior|].
  cbn [completes]. now rewrite !gpr_eqb_refl.
Qed.

Lemma prior_root k root start side n need al :
  justifies k root start (GuardTest (Some side) n need al) = true ->
  known_root (claims k) root = true.
Proof.
  intro Test. apply existsb_exists in Test as (c & Here & Ready).
  destruct start as [r d], c as [|g [s i] m b u]; [discriminate|].
  cbn [completes] in Ready. rewrite !andb_true_iff, gpr_eqb_eq in Ready.
  destruct Ready as [[<- _] _].
  exact (known_from_interval _ _ _ _ _ _ Here).
Qed.


(** ## The signed lower comparison

    A negative displacement can take an address below
    zero. The lower test uses a signed comparison so
    that a wrapped address fails. Even a read must still
    consult the flag that marks a freed object. *)

Definition lower_only fail (write : bool) :=
  [ins "cmp" "q" [reg "rcx"; reg "rax"]; ins0 "jl" [sym fail];
   ins "test" "b" [imm (if write then 6 else 4); mem (-2) "rcx"];
   ins0 "jnz" [sym fail]].

Lemma lower_only_segment a code cx table pc k root fail write :
  known_reg (words k) RCX = Some (Origin root 0) ->
  known_root (claims k) root = true ->
  checked_edge weaker table k (label_pc code fail) = true ->
  segment a code cx table pc k (lower_only fail write)
    (repeat (Some k) 4) (Some k).
Proof.
  intros Lower Known Handler.
  unfold lower_only. cbn [repeat].
  eapply segment_cons with (mid := k).
  { apply segment_next, explain_local. now destruct k as [[reg slots] cs]. }
  eapply segment_cons with (mid := k).
  { eapply segment_test; [apply explain_local; now destruct k|exact Handler]. }
  eapply segment_cons with (mid := k).
  { apply segment_next. eapply test_flags; [now destruct write|exact Lower|exact Known]. }
  eapply segment_test; [apply explain_local; now destruct k|exact Handler].
Qed.

Definition half_lines fail side kind :=
  match side with
  | Lower => lower_only fail (ck_write kind)
  | Upper => upper_check kind fail ++
      (if ck_write kind then [] else [ins "test" "b" [imm 4; mem (-2) "rcx"]; ins0 "jnz" [sym fail]])
  end.

Definition half_rows (k : knowledge) cx side n r al :=
  repeat (Some k) (List.length (guard_lines cx (Some side) n r al)).


(** ## Learning a second interval

    Both branches can use a common failure handler.
    The certificate retains all prior claims while it
    checks the remaining bound, the flags and any
    alignment test. The next instruction can add the
    new interval to those claims. *)

Theorem half_segment a code cx table pc k root start side n r al :
  supported_check n al ->
  supplied a root = true ->
  known_reg (words k) RCX = Some (Origin root 0) ->
  known_reg (words k) RAX = Some start ->
  known_reg (words k) RDX = None ->
  justifies k root start (GuardTest (Some side) n r al) = true ->
  let kind := mkKind n (rights_write r) al in
  let lines := guard_lines cx (Some side) n r al in
  placed code pc lines ->
  checked_edge weaker table k (label_pc code (check_fail_label cx kind)) = true ->
  segment a code cx table pc k lines (half_rows k cx side n r al) (Some k) /\
  extends_claims (grant k (Span root start n r al))
    (learn a code (pc + List.length lines) cx k).
Proof.
  intros Supported Supplied Lower Address Scratch Prior kind lines Here Handler.
  pose proof (prior_root _ _ _ _ _ _ _ Prior) as Known.
  set (fail := check_fail_label cx kind) in *.
  split.
  - unfold half_rows. fold lines.
    change lines with (half_lines fail side kind ++ align_check al fail).
    rewrite length_app, repeat_app.
    eapply segment_join with (mid := k).
    + destruct side.
      * cbn [half_lines]. rewrite length_app, repeat_app.
        eapply segment_join with (mid := k).
        -- apply (upper_segment _ _ _ _ _ _ root);
             [exact (proj1 Supported)|exact Lower|exact Scratch|exact Known|exact Handler].
        -- destruct (ck_write kind); [apply segment_nil|].
           cbn [List.length repeat]. eapply segment_cons with (mid := k).
           { apply segment_next. exact (test_flags _ _ _ _ _ _ 4 eq_refl Lower Known). }
           eapply segment_test; [apply explain_local; now destruct k|exact Handler].
      * exact (lower_only_segment _ _ _ _ _ _ _ _ _ Lower Known Handler).
    + apply alignment_segment; [exact (proj2 Supported)|exact Handler].
  - apply grant_learned.
    eapply (guard_claim _ _ _ _ _ _ _ (GuardTest (Some side) n r al));
      [|exact Supplied|exact Lower|exact Address|exact Prior].
    apply guard_before_spec. split; [exact Supported|].
    exists pc. split; [reflexivity|now apply placed_instructions].
Qed.


(** A client that needs only the new interval can use
    the same rule for a full check and a half check.
    The full check uses the nonzero fact internally. The
    interval itself suffices for later header reads. *)
Definition guard_rows k root cx side n r al :=
  match side with
  | None => full_rows k root cx (mkKind n (rights_write r) al)
  | Some b => half_rows k cx b n r al
  end.

Lemma guard_rows_size k root cx side n r al :
  List.length (guard_rows k root cx side n r al) =
    List.length (guard_lines cx side n r al).
Proof.
  destruct side as [b|].
  - apply repeat_length.
  - change (guard_lines cx None n r al) with (access_check cx (mkKind n (rights_write r) al)).
    cbn [guard_rows]. unfold full_rows, access_check.
    rewrite !length_app, !repeat_length. reflexivity.
Qed.

Theorem guarded_segment a code cx table pc k root start side n r al :
  supported_check n al ->
  supplied a root = true ->
  known_reg (words k) RCX = Some (Origin root 0) ->
  known_reg (words k) RAX = Some start ->
  known_reg (words k) RDX = None ->
  justifies k root start (GuardTest side n r al) = true ->
  let kind := mkKind n (rights_write r) al in
  let lines := guard_lines cx side n r al in
  placed code pc lines ->
  checked_edge weaker table k (label_pc code (check_fail_label cx kind)) = true ->
  segment a code cx table pc k lines (guard_rows k root cx side n r al) (Some k) /\
  extends_claims (grant k (Span root start n r al))
    (learn a code (pc + List.length lines) cx k).
Proof.
  intros Supported Supplied Lower Address Scratch Prior kind lines Here Handler.
  destruct side as [b|].
  - exact (half_segment _ _ _ _ _ _ _ _ _ _ _ _ Supported Supplied Lower Address
              Scratch Prior Here Handler).
  - destruct (full_segment _ _ _ _ _ _ root n r al Supported Supplied Lower Scratch Here Handler)
      as [Full _].
    split.
    + eapply segment_weaken; [exact Full|apply grant_weaker].
    + apply grant_full; [|exact Supplied|exact Lower|exact Address].
      apply guard_before_spec. split; [exact Supported|].
      exists pc. split; [reflexivity|now apply placed_instructions].
Qed.
