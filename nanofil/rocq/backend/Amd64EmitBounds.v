(** The checker accepts each line of a full bounds
    check, including the two header reads on a write.
    Every failure branch can use the same handler. On
    success, the next instruction can learn the entire
    interval of the check. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain
  Amd64Checks Amd64Guarded Amd64LoopGuard Amd64AuditGuard Amd64AuditFindGuard
  Amd64AuditOperand Amd64EmitSpan.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.

(** ## Scratch registers

    A certificate can forget a result held in a scratch
    register. All the other register origins, stack words
    and claims remain available to the following line. *)

Lemma scratch_weaker k op r :
  known_reg (words k) r = None ->
  (forall other, other <> r ->
    known_reg (update_registers op (words k)) other = known_reg (words k) other) ->
  weaker (propagate op None k) k = true.
Proof.
  intros Gone Keep. apply knowledge_order. split; [split|apply incl_refl].
  - intros other o Have. cbn [propagate words update_words].
    rewrite Keep; [assumption|]. intros ->. congruence.
  - cbn [propagate words update_words]. rewrite update_registers_slots. trivial.
Qed.

Lemma explains_scratch a code cx pc k l op r :
  audit_decode l = Some op ->
  check_saves k op = true ->
  permission a k op = Some None ->
  known_reg (words k) r = None ->
  (forall other, other <> r ->
    known_reg (update_registers op (words k)) other = known_reg (words k) other) ->
  recover_frame op k (propagate op None k) = propagate op None k ->
  explains a code cx pc k l k (successors op).
Proof.
  intros Decode Saves Permit Gone Keep Frame.
  eapply explain_less; [|exact (scratch_weaker _ _ _ Gone Keep)].
  eapply explain_instruction; [exact Decode|apply learned_extends|].
  unfold local_transfer. rewrite Saves, Permit. cbn [option_map]. now rewrite Frame.
Qed.

Lemma remember_other a r value other :
  other <> r -> known_reg (remember_reg a r value) other = known_reg a other.
Proof.
  intro Ne. cbn [remember_reg known_reg].
  destruct (gpr_eqb other r) eqn:Eq; [now apply gpr_eqb_eq in Eq|reflexivity].
Qed.

(** ## The upper bound and the flags

    Both reads use the capability in RCX. The null test
    has already established that it denotes an object.
    RDX holds the upper bound minus the size, and the
    certificate can forget that intermediate value. *)

Lemma claim_root_known k root :
  In (Nonzero root) (claims k) -> known_root (claims k) root = true.
Proof.
  intro Known. apply existsb_exists. exists (Nonzero root).
  split; [assumption|apply gpr_eqb_refl].
Qed.

Lemma upper_read a code cx pc k root :
  known_reg (words k) RCX = Some (Origin root 0) ->
  known_reg (words k) RDX = None ->
  In (Nonzero root) (claims k) ->
  explains a code cx pc k (ins "mov" "q" [mem (-16) "rcx"; reg "rdx"]) k [None].
Proof.
  intros Lower Scratch Known.
  eapply (explains_scratch _ _ _ _ _ _ (Ordinary (ILoad S64 (mkAddress RCX (-16)) RDX)) RDX);
    try reflexivity; try assumption.
  - change (check_operand a k (Ordinary (ILoad S64 (mkAddress RCX (-16)) RDX))
              (mkAddress RCX (-16)) 8 Read = Some None).
    unfold check_operand, address_origin. cbn [address_base address_displacement].
    rewrite Lower.
    pose proof (claim_root_known _ _ Known) as Root.
    cbn [offset_origin area_of allow_origin allow_header]. now rewrite Root.
  - intros. now apply remember_other.
Qed.

Lemma subtract_size a code cx pc k n :
  (0 < n < 2 ^ 31)%Z ->
  known_reg (words k) RDX = None ->
  explains a code cx pc k (ins "sub" "q" [imm n; reg "rdx"]) k [None].
Proof.
  intros Size Scratch.
  eapply (explains_scratch _ _ _ _ _ _ (Ordinary (IBinary BSub S64 (SImm n) RDX)) RDX);
    try reflexivity; try assumption.
  - lazy -[immediate_fits fits_signed].
    assert (Fits : immediate_fits S64 n = true).
    { change ((-2147483648 <=? n) && (n <? 2147483648) = true)%Z.
      rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. lia. }
    now rewrite Fits.
  - intros. now apply remember_other.
Qed.

Lemma test_flags a code cx pc k root mask :
  immediate_fits S8 mask = true ->
  known_reg (words k) RCX = Some (Origin root 0) ->
  In (Nonzero root) (claims k) ->
  explains a code cx pc k (ins "test" "b" [imm mask; mem (-2) "rcx"]) k [None].
Proof.
  intros Fits Lower Known.
  pose proof (claim_root_known _ _ Known) as Root.
  set (op := TestByte mask (mkAddress RCX (-2))).
  assert (Permit : permission a k op = Some None).
  { change (check_operand a k op (mkAddress RCX (-2)) 1 Read = Some None).
    unfold check_operand, address_origin. cbn [address_base address_displacement].
    rewrite Lower. cbn [offset_origin area_of allow_origin allow_header]. now rewrite Root. }
  eapply (explain_instruction _ _ _ _ _ _ _ op).
  - unfold op. lazy -[immediate_fits]. now rewrite Fits.
  - apply learned_extends.
  - unfold local_transfer. rewrite Permit. now destruct k.
Qed.

Lemma grant_weaker k c : weaker (grant k c) k = true.
Proof. apply extends_weaker. split; [reflexivity|]. intros x Here. now right. Qed.

(** ## The lower bound

    The branch on zero jumps to the handler with the
    original facts. The comparison on the next line
    can use the result of that branch. The second branch
    can forget the result when it enters the same handler. *)

Definition lower_lines fail :=
  nonzero_lines fail ++
  [ins "cmp" "q" [reg "rcx"; reg "rax"]; ins0 "jb" [sym fail]].

Definition lower_rows k root :=
  [Some k;Some k;Some k;Some (grant k (Nonzero root))].

Lemma lower_segment a code cx table pc k root fail :
  nonzero_before code (pc + 2) = true ->
  supplied a root = true ->
  known_reg (words k) RCX = Some (Origin root 0) ->
  checked_edge weaker table k (label_pc code fail) = true ->
  segment a code cx table pc k (lower_lines fail) (lower_rows k root)
    (Some (grant k (Nonzero root))).
Proof.
  intros Test Supplied Lower Handler.
  replace (pc + 2) with (S (S pc)) in Test by lia.
  unfold lower_lines, lower_rows, nonzero_lines. cbn [app].
  eapply segment_cons with (mid := k).
  { apply segment_next, explain_local. now destruct k as [[reg slots] cs]. }
  eapply segment_cons with (mid := k).
  { eapply segment_test; [apply explain_local; now destruct k|exact Handler]. }
  eapply segment_cons with (mid := grant k (Nonzero root)).
  { apply segment_next.
    eapply (explain_instruction _ _ _ _ _ _ _ (Ordinary (IBinary BCmp S64 (SReg RCX) RAX))).
    - reflexivity.
    - exact (grant_nonzero a code _ cx k root Test Supplied Lower).
    - now destruct k as [[reg slots] cs]. }
  eapply segment_test; [apply explain_local; now destruct k|].
  eapply stronger_edge; [apply grant_weaker|exact Handler].
Qed.

(** ## The rest of the guard

    An upper check always compares the requested range
    with the object bound. A write also tests the flags.
    Only alignments greater than one add a final branch. *)

Lemma upper_segment a code cx table pc k root fail kind :
  (0 < ck_size kind < 2 ^ 31)%Z ->
  known_reg (words k) RCX = Some (Origin root 0) ->
  known_reg (words k) RDX = None ->
  In (Nonzero root) (claims k) ->
  checked_edge weaker table k (label_pc code fail) = true ->
  segment a code cx table pc k (upper_check kind fail)
    (repeat (Some k) (List.length (upper_check kind fail))) (Some k).
Proof.
  intros Size Lower Scratch Known Handler.
  unfold upper_check. cbn [app List.length repeat].
  eapply segment_cons with (mid := k).
  { apply segment_next. exact (upper_read _ _ _ _ _ _ Lower Scratch Known). }
  eapply segment_cons with (mid := k).
  { apply segment_next. now apply subtract_size. }
  eapply segment_cons with (mid := k).
  { eapply segment_test; [apply explain_local; now destruct k|exact Handler]. }
  eapply segment_cons with (mid := k).
  { apply segment_next, explain_local. now destruct k as [[reg slots] cs]. }
  eapply segment_cons with (mid := k).
  { eapply segment_test; [apply explain_local; now destruct k|exact Handler]. }
  unfold write_check. destruct (ck_write kind); [|apply segment_nil].
  cbn [List.length repeat]. eapply segment_cons with (mid := k).
  { apply segment_next. exact (test_flags _ _ _ _ _ _ 6 eq_refl Lower Known). }
  eapply segment_test; [apply explain_local; now destruct k|exact Handler].
Qed.

Lemma alignment_segment a code cx table pc k fail al :
  (al = 1 \/ al = 2 \/ al = 4 \/ al = 8)%Z ->
  checked_edge weaker table k (label_pc code fail) = true ->
  segment a code cx table pc k (align_check al fail)
    (repeat (Some k) (List.length (align_check al fail))) (Some k).
Proof.
  intros Align Handler. destruct Align as [-> | [-> | [-> | ->]]].
  { apply segment_nil. }
  all: cbn [align_check List.length repeat]; eapply segment_cons with (mid := k).
  all: first [apply segment_next, explain_local; now destruct k as [[reg slots] cs]
             |eapply segment_test; [apply explain_local; now destruct k|exact Handler]].
Qed.

Definition full_rows k root cx kind :=
  let fail := check_fail_label cx kind in
  let row := Some (grant k (Nonzero root)) in
  lower_rows k root ++ repeat row (List.length (upper_check kind fail))
    ++ repeat row (List.length (align_check (ck_align kind) fail)).

Theorem full_segment a code cx table pc k root n r al :
  supported_check n al ->
  supplied a root = true ->
  known_reg (words k) RCX = Some (Origin root 0) ->
  known_reg (words k) RDX = None ->
  let kind := mkKind n (rights_write r) al in
  let lines := access_check cx kind in
  placed code pc lines ->
  checked_edge weaker table k (label_pc code (check_fail_label cx kind)) = true ->
  let post := grant k (Nonzero root) in
  segment a code cx table pc k lines (full_rows k root cx kind) (Some post) /\
  forall start, known_reg (words k) RAX = Some start ->
    extends_claims (grant post (Span root start n r al))
      (learn a code (pc + List.length lines) cx post).
Proof.
  intros Supported Supplied Lower Scratch kind lines Here Handler post.
  pose proof (placed_instructions _ _ _ Here) as Placed.
  split.
  - pose proof (full_guard_nonzero code pc cx n r al Placed) as Test.
    assert (Branch : checked_edge weaker table post
      (label_pc code (check_fail_label cx kind)) = true).
    { eapply stronger_edge; [apply grant_weaker|exact Handler]. }
    change lines with
      (lower_lines (check_fail_label cx kind) ++ upper_check kind (check_fail_label cx kind)
       ++ align_check (ck_align kind) (check_fail_label cx kind)).
    unfold full_rows. eapply segment_join with (mid := post).
    + exact (lower_segment _ _ _ _ _ _ _ _ Test Supplied Lower Handler).
    + eapply segment_join with (mid := post).
      * apply (upper_segment _ _ _ _ _ _ root); [exact (proj1 Supported)|exact Lower|
          exact Scratch|now left|exact Branch].
      * apply alignment_segment; [exact (proj2 Supported)|exact Branch].
  - intros start Address. apply grant_full; [|exact Supplied|exact Lower|exact Address].
    apply guard_before_spec. split; [exact Supported|]. exists pc. now split.
Qed.
