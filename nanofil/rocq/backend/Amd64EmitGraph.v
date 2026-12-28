(** A proof for one [[block|basic block]] can assume
    that each branch reaches the facts advertised at
    its target. We assemble these local proofs and
    discharge the assumptions for the entire graph.
    A loop needs the same proof at its backedge as at
    its first entry. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain Amd64EmitPair Amd64EmitLinks.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.


Lemma fragment_placement {A B} (expand : A -> list B) xs x code pc :
  In x xs -> placed code pc (flat_map expand xs) ->
  exists at_pc, placed code at_pc (expand x).
Proof.
  revert pc. induction xs as [|y ys IH]; intros pc Found Location; [contradiction|].
  cbn [flat_map] in Location. apply placed_append in Location as [Head Tail].
  destruct Found as [->|Later].
  - exists pc. assumption.
  - eapply IH; eassumption.
Qed.

Definition proves_fragment a code cx fs f :=
  forall table, graph_edges code table fs ->
  forall pc, placed code pc (fragment_code f) ->
  segment a code cx table (S pc) (frag_start f) (frag_body f) (frag_rows f) None.

Definition opens_fragment f :=
  frag_body f <> [] /\ hd_error (frag_rows f) = Some (Some (frag_start f)).

(** ## Obtaining the entry edges

    We first use the table of entry facts to get
    the length of every segment. Replacing the empty
    interior rows with the compiler's proposal now
    preserves the positions of all entry facts. *)

Theorem completed_links a code cx prefix fs tail :
  code = graph_code prefix fs tail ->
  unshadowed prefix fs ->
  (forall f, In f fs -> opens_fragment f) ->
  (forall f, In f fs -> proves_fragment a code cx fs f) ->
  graph_edges code (graph_table frag_rows prefix fs tail) fs.
Proof.
  intros -> Names Open Local. apply links_of_fragments; [exact Names|].
  pose proof (initial_links prefix fs tail Names (fun f H => proj1 (Open f H))) as Links.
  intros f Member. split; [|exact (proj2 (Open f Member))].
  destruct (fragment_placement fragment_code fs f _ _ Member
    (placed_slice prefix _ tail)) as [pc At].
  exact (proj1 (Local _ Member _ Links pc At)).
Qed.


(** ## Checking all rows

    The rows for a label and its trailing gap are
    empty. All the work happens in the segment between
    them. Even a branch to another fragment must pass
    the ordinary check on the row it reaches. *)

Lemma fragment_checked a code cx fs table f pc :
  proves_fragment a code cx fs f ->
  graph_edges code table fs ->
  placed code pc (fragment_code f) ->
  placed table pc (fragment_rows frag_rows f) ->
  List.length (fragment_rows frag_rows f) = List.length (fragment_code f) /\
  check_rows code weaker (abi_transfer a code cx) table pc (fragment_rows frag_rows f) = true.
Proof.
  intros Proved Edges At Rows.
  destruct (Proved table Edges pc At) as [Size Run].
  unfold fragment_code, fragment_rows. cbn [List.length check_rows].
  rewrite !length_app, blanks_length, Size. split; [reflexivity|].
  destruct At as [_ At]. apply placed_append in At as [Body _].
  destruct Rows as [_ Rows]. apply placed_append in Rows as [Here _].
  rewrite fragment_split, blanks_checked, (proj2 (Run Body Here I)). reflexivity.
Qed.

Lemma fragments_checked a code cx fs table parts pc :
  (forall f, In f parts -> proves_fragment a code cx fs f) ->
  graph_edges code table fs ->
  placed code pc (flat_map fragment_code parts) ->
  placed table pc (flat_map (fragment_rows frag_rows) parts) ->
  List.length (flat_map (fragment_rows frag_rows) parts) =
    List.length (flat_map fragment_code parts) /\
  check_rows code weaker (abi_transfer a code cx) table pc
    (flat_map (fragment_rows frag_rows) parts) = true.
Proof.
  revert pc. induction parts as [|f parts IH]; intros pc Proved Edges At Rows.
  - now split.
  - cbn [flat_map] in At,Rows.
    apply placed_append in At as [Head Rest].
    apply placed_append in Rows as [Here More].
    destruct (fragment_checked _ _ _ _ _ _ _ (Proved f (or_introl eq_refl)) Edges Head Here)
      as [Length Checked].
    rewrite Length in More.
    destruct (IH _ (fun g H => Proved g (or_intror H)) Edges Rest More) as [Size Tail].
    cbn [flat_map]. now rewrite !length_app, fragment_split, Length, Size, Checked, Tail.
Qed.

Theorem graph_checked a code entry cx prefix fs tail :
  code = graph_code prefix fs tail ->
  (exists f, In f fs /\ frag_name f = entry /\ frag_start f = starts) ->
  unshadowed prefix fs ->
  (forall f, In f fs -> opens_fragment f) ->
  (forall f, In f fs -> proves_fragment a code cx fs f) ->
  abi_table a code entry cx (graph_table frag_rows prefix fs tail) = true.
Proof.
  intros Layout (f & Member & <- & Start) Names Open Local.
  pose proof (completed_links a code cx prefix fs tail Layout Names Open Local) as Links.
  assert (Placed : placed code (List.length prefix) (flat_map fragment_code fs)).
  { rewrite Layout. apply placed_slice. }
  assert (Here : placed (graph_table frag_rows prefix fs tail) (List.length prefix)
      (flat_map (fragment_rows frag_rows) fs)).
  { unfold graph_table. rewrite <- (blanks_length prefix). apply placed_slice. }
  destruct (fragments_checked _ _ _ _ _ _ _ Local Links Placed Here) as [Size Checked].
  unfold abi_table,check_control. rewrite <- Start, (Links _ Member).
  unfold graph_table at 1 3.
  rewrite !fragment_split, !blanks_checked, !blanks_length. cbn [andb Nat.add].
  rewrite Checked, Layout. unfold graph_code.
  now rewrite !length_app, !blanks_length, Size, Nat.eqb_refl.
Qed.
