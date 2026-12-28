(** We connect local instruction proofs to the checker
    for the complete assembly listing. A branch skips
    its destination label, even when the next line is
    another label. The first row after the label can
    ask for fewer facts than the label advertises. *)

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
  Amd64AuditOperand Amd64EmitSpan Amd64AuditArrival Amd64EmitBounds Amd64EmitHalf Amd64EmitPair Amd64EmitLinks
  Amd64EmitGraph Amd64EmitArrival Amd64EmitSequence.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.


(** ## Resolving all branches

    The local proofs describe the code independently
    of the table used to look up branch targets. We
    use a table that asks for no facts to recover the
    lengths and entry requirements of the sequences.
    We then resolve every branch in the real table. *)

Definition no_requirements := Knowledge (Facts (fun _ => None) []) [].

Lemma locate_label code name :
  In (label name) code ->
  exists i, label_pc code name = Some i /\ i <= List.length code.
Proof.
  induction code as [|l code IH]; [contradiction|].
  cbn [label_pc List.length]. destruct (seek name l) eqn:Find.
  - intros [Eq|Member].
    + subst l. cbn [seek label] in Find. now rewrite String.eqb_refl in Find.
    + destruct (IH Member) as (i & -> & Bound).
      exists (S i). split; [reflexivity|lia].
  - intros _. exists 1. split; [reflexivity|lia].
Qed.

Definition probe_table code := repeat (Some no_requirements) (S (List.length (code : list line))).

Lemma probe_links prefix fs tail :
  let code := graph_code prefix fs tail in graph_edges code (probe_table code) fs.
Proof.
  intros code f Member.
  assert (Here : In (label (frag_name f)) code).
  { unfold code, graph_code. apply in_or_app. right. apply in_or_app. left.
    apply in_flat_map. exists f. split; [exact Member|now left]. }
  destruct (locate_label _ _ Here) as (i & Found & Bound).
  unfold checked_edge, probe_table. rewrite Found, nth_error_repeat by lia.
  apply knowledge_order. split; [split|].
  - intros r o Eq. discriminate.
  - intros d o. contradiction.
  - intros c. contradiction.
Qed.

Definition agrees_at_labels fs :=
  forall f g, In f fs -> In g fs ->
    frag_name f = frag_name g -> frag_start f = frag_start g.

Lemma skip_instructions name ls :
  Forall instruction_only ls -> skips_label name ls = true.
Proof.
  rewrite Forall_forall. intro All. unfold skips_label. apply forallb_forall.
  intros l Member. specialize (All _ Member). destruct l; try contradiction. reflexivity.
Qed.


Lemma find_sequence a code cx table fs after extra target :
  sequence_chain a code cx table fs None ->
  agrees_at_labels fs -> In target fs ->
  checked_edge weaker (flat_map (fragment_rows frag_rows) fs ++ extra) (frag_start target)
    (label_pc (flat_map fragment_code fs ++ after) (frag_name target)) = true.
Proof.
  induction fs as [|f fs IH]; [contradiction|].
  intros [Empty [[Inst Head Run] More]] Agree Member.
  cbn [flat_map]. rewrite <- !app_assoc.
  destruct (String.eqb (frag_name f) (frag_name target)) eqn:Match.
  - cbn [fragment_code fragment_rows app label_pc label seek]. rewrite Match.
    apply String.eqb_eq in Match. rewrite <- (Agree f target (or_introl eq_refl) Member Match).
    rewrite Empty. destruct (frag_rows f) as [|[k|] rows].
    + destruct fs; [contradiction|exact Head].
    + exact Head.
    + contradiction.
  - assert (Later : In target fs).
    { destruct Member as [->|Later]; [now rewrite String.eqb_refl in Match|exact Later]. }
    rewrite (edge_skip _ _ (fragment_code f) (fragment_rows frag_rows f)).
    + apply IH; [exact More| |exact Later].
      intros g h G H. apply Agree; now right.
    + unfold fragment_code. rewrite Empty, app_nil_r.
      cbn [skips_label forallb label seek]. rewrite Match. now apply skip_instructions.
    + unfold fragment_rows, fragment_code. cbn [List.length].
      now rewrite !length_app, blanks_length, (proj1 (Run 0)).
Qed.

Definition runs_layout a code cx fs :=
  forall table, graph_edges code table fs -> sequence_chain a code cx table fs None.

Lemma sequence_links a code cx prefix fs tail :
  code = graph_code prefix fs tail ->
  (forall f, In f fs -> skips_label (frag_name f) prefix = true) ->
  agrees_at_labels fs ->
  runs_layout a code cx fs ->
  graph_edges code (graph_table frag_rows prefix fs tail) fs.
Proof.
  intros -> Prefix Agree Run target Member.
  specialize (Run _ (probe_links prefix fs tail)).
  unfold graph_code, graph_table. rewrite edge_skip by (try apply blanks_length; now apply Prefix).
  exact (find_sequence _ _ _ _ _ _ _ _ Run Agree Member).
Qed.


(** ## Checking the whole listing

    A label has an identity transfer. We prepend its
    row to the proof of its body and join it to the
    next sequence. The checker can skip the blank rows
    for the directives around the function. *)

Lemma sequence_label a code cx table pc f fs :
  frag_gap f = [] ->
  sequence_ok a code cx table (frag_start f) (frag_body f) (frag_rows f)
    (next_start fs None) ->
  placed code pc (fragment_code f) ->
  placed table pc (fragment_rows frag_rows f) ->
  placed table (pc + List.length (fragment_rows frag_rows f))
    (flat_map (fragment_rows frag_rows) fs) ->
  List.length (fragment_rows frag_rows f) = List.length (fragment_code f) /\
  arrival_rows a code cx table pc (fragment_rows frag_rows f) = true.
Proof.
  intros Empty [_ _ Body] At Rows More.
  pose proof (Body (S pc)) as Step.
  pose proof (join_next _ _ _ fs (proj1 Step) More) as Join.
  replace (fallthrough f fs) with (next_start fs None) in Join.
  2: { unfold fallthrough. now rewrite Empty. }
  unfold fragment_code, fragment_rows in At, Rows |- *.
  rewrite Empty, app_nil_r in At. rewrite Empty, app_nil_r in Rows.
  rewrite Empty, !app_nil_r. cbn [List.length].
  split; [now rewrite (proj1 Step)|].
  pose proof (ordinary_segment _ _ _ _ _ _ _ _ _
    (label_segment a code cx table pc (frag_name f) (frag_start f))) as Label.
  assert (Next : arrival_segment a code cx table (pc + List.length [label (frag_name f)])
          (frag_start f) (frag_body f) (frag_rows f) (next_start fs None)).
  { cbn [List.length]. rewrite Nat.add_1_r. exact Step. }
  destruct (arrival_join _ _ _ _ _ _ _ _ _ _ _ _ Label Next) as [_ Run].
  refine (proj2 (Run At Rows _)). cbn [List.length app]. now rewrite Nat.add_succ_r.
Qed.

Lemma check_sequences a code cx table fs pc :
  sequence_chain a code cx table fs None ->
  placed code pc (flat_map fragment_code fs) ->
  placed table pc (flat_map (fragment_rows frag_rows) fs) ->
  arrival_rows a code cx table pc (flat_map (fragment_rows frag_rows) fs) = true.
Proof.
  revert pc. induction fs as [|f fs IH]; [reflexivity|].
  intros pc [Empty [Body More]] At Rows.
  cbn [flat_map] in At, Rows |- *.
  apply placed_append in At as [Head Rest].
  apply placed_append in Rows as [Here Tail].
  destruct (sequence_label _ _ _ _ _ _ _ Empty Body Head Here Tail) as [Size Checked].
  rewrite Size in Tail. rewrite arrival_split, Size, Checked. exact (IH _ More Rest Tail).
Qed.


Lemma arrival_blanks a code cx table pc ls :
  arrival_rows a code cx table pc (blanks ls) = true.
Proof.
  eapply carry_rows; [apply ordinary_edge|apply blanks_checked].
Qed.

Theorem arrival_layout a code entry cx prefix fs tail :
  code = graph_code prefix fs tail ->
  (exists f, In f fs /\ frag_name f = entry /\ frag_start f = starts) ->
  (forall f, In f fs -> skips_label (frag_name f) prefix = true) ->
  agrees_at_labels fs ->
  runs_layout a code cx fs ->
  arrival_table a code entry cx (graph_table frag_rows prefix fs tail) = true.
Proof.
  intros Layout (f & Member & <- & Start) Prefix Agree Run.
  pose proof (sequence_links _ _ _ _ _ _ Layout Prefix Agree Run) as Links.
  specialize (Run _ Links).
  assert (Placed : placed code (List.length prefix) (flat_map fragment_code fs)).
  { rewrite Layout. apply placed_slice. }
  assert (Here : placed (graph_table frag_rows prefix fs tail) (List.length prefix)
      (flat_map (fragment_rows frag_rows) fs)).
  { unfold graph_table. rewrite <- (blanks_length prefix). apply placed_slice. }
  pose proof (check_sequences _ _ _ _ _ _ Run Placed Here) as Checked.
  unfold arrival_table, check_control. rewrite !andb_true_iff, number_rows_length.
  split.
  - split.
    + rewrite Layout. unfold graph_code, graph_table.
      now rewrite !length_app, !blanks_length, (sequence_size _ _ _ _ _ _ Run), Nat.eqb_refl.
    + rewrite <- Start. exact (ordinary_edge _ _ _ _ _ _ (Links f Member)).
  - change (arrival_rows a code cx (graph_table frag_rows prefix fs tail) 0
      (graph_table frag_rows prefix fs tail) = true).
    unfold graph_table at 2. rewrite !arrival_split, !arrival_blanks, blanks_length.
    cbn [Nat.add]. now rewrite Checked.
Qed.
