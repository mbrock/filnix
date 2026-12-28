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

Definition proves_toward a code cx fs f out :=
  forall table, graph_edges code table fs ->
  forall pc, placed code pc (fragment_code f) ->
  segment a code cx table (S pc) (frag_start f) (frag_body f) (frag_rows f) out.

Definition proves_fragment a code cx fs f := proves_toward a code cx fs f None.

(** When a fragment has a gap or comes last, its
    proof must close every path. Otherwise a final
    fallthrough can supply the facts at the next
    label. *)
Definition fallthrough f after :=
  match frag_gap f, after with
  | [], g :: _ => Some (frag_start g)
  | _, _ => None
  end.

Fixpoint proves_layout a code cx fs parts :=
  match parts with
  | [] => True
  | f :: after =>
      proves_toward a code cx fs f (fallthrough f after) /\
      proves_layout a code cx fs after
  end.

Lemma closed_fragment a code cx fs f out :
  proves_fragment a code cx fs f -> proves_toward a code cx fs f out.
Proof.
  intros Proved table Links pc At.
  destruct (Proved table Links pc At) as [Length Good].
  split; [exact Length|]. intros Code Rows _. exact (Good Code Rows I).
Qed.

Lemma closed_layout a code cx fs parts :
  (forall f, In f parts -> proves_fragment a code cx fs f) ->
  proves_layout a code cx fs parts.
Proof.
  induction parts as [|f parts IH]; intro All; [exact I|].
  split; [apply closed_fragment, All; now left|].
  apply IH. intros g Found. apply All. now right.
Qed.

Lemma layout_member a code cx fs parts f :
  proves_layout a code cx fs parts -> In f parts ->
  exists out, proves_toward a code cx fs f out.
Proof.
  induction parts as [|g parts IH]; [contradiction|].
  intros [First Rest] [<-|Member]; [eexists; exact First|now apply IH].
Qed.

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
  proves_layout a code cx fs fs ->
  graph_edges code (graph_table frag_rows prefix fs tail) fs.
Proof.
  intros -> Names Open Local. apply links_of_fragments; [exact Names|].
  pose proof (initial_links prefix fs tail Names (fun f H => proj1 (Open f H))) as Links.
  intros f Member. split; [|exact (proj2 (Open f Member))].
  destruct (fragment_placement fragment_code fs f _ _ Member
    (placed_slice prefix _ tail)) as [pc At].
  destruct (layout_member _ _ _ _ _ f Local Member) as [out Run].
  exact (proj1 (Run _ Links pc At)).
Qed.


(** ## Checking all rows

    The label has an identity transfer. We check that
    row and the body of the fragment together. A gap
    has no active rows, and its presence rules out
    fallthrough from the body. *)

Lemma label_segment a code cx table pc name k :
  segment a code cx table pc k [label name] [Some k] (Some k).
Proof.
  apply segment_next. exists k. split; [reflexivity|apply self_edge].
Qed.

Lemma join_next table pc f after :
  List.length (frag_rows f) = List.length (frag_body f) ->
  placed table (pc + List.length (fragment_rows frag_rows f))
    (flat_map (fragment_rows frag_rows) after) ->
  joins table (S pc + List.length (frag_body f)) (fallthrough f after).
Proof.
  intro Size. unfold fragment_rows, fallthrough.
  destruct (frag_gap f) as [|l gap]; [|intros; exact I].
  destruct after as [|g after]; [intros; exact I|].
  cbn [flat_map app placed List.length]. intros [First _].
  unfold joins, checked_edge. rewrite <- Size. cbn [Nat.add].
  cbn [blanks] in First. rewrite Nat.add_succ_r, app_nil_r in First. now rewrite First, self_edge.
Qed.

Lemma fragment_checked a code cx fs table f after pc :
  proves_toward a code cx fs f (fallthrough f after) ->
  graph_edges code table fs ->
  placed code pc (fragment_code f) ->
  placed table pc (fragment_rows frag_rows f) ->
  placed table (pc + List.length (fragment_rows frag_rows f))
    (flat_map (fragment_rows frag_rows) after) ->
  List.length (fragment_rows frag_rows f) = List.length (fragment_code f) /\
  check_rows code weaker (abi_transfer a code cx) table pc (fragment_rows frag_rows f) = true.
Proof.
  intros Proved Edges At Rows More.
  pose proof (Proved table Edges pc At) as Body.
  pose proof (segment_cons _ _ _ _ _ _ _ _ _ _ _
    (label_segment a code cx table pc (frag_name f) (frag_start f)) Body) as [_ Run].
  pose proof (proj1 Body) as Size.
  unfold fragment_code, fragment_rows. cbn [List.length].
  rewrite !length_app, blanks_length, Size. split; [reflexivity|].
  change (check_rows code weaker (abi_transfer a code cx) table pc ((Some (frag_start f) :: frag_rows f) ++ blanks (frag_gap f)) = true).
  rewrite fragment_split, blanks_checked, andb_true_r.
  change (placed code pc ((label (frag_name f) :: frag_body f) ++ frag_gap f)) in At.
  change (placed table pc ((Some (frag_start f) :: frag_rows f) ++ blanks (frag_gap f))) in Rows.
  apply placed_append in At as [Here _]. apply placed_append in Rows as [These _].
  refine (proj2 (Run Here These _)).
  cbn [List.length]. rewrite Nat.add_succ_r. apply (join_next _ _ _ after Size More).
Qed.

Lemma fragments_checked a code cx fs table parts pc :
  proves_layout a code cx fs parts ->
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
    destruct Proved as [First Later].
    destruct (fragment_checked _ _ _ _ _ _ _ _ First Edges Head Here More)
      as [Length Checked].
    rewrite Length in More.
    destruct (IH _ Later Edges Rest More) as [Size Tail].
    cbn [flat_map]. now rewrite !length_app, fragment_split, Length, Size, Checked, Tail.
Qed.

Theorem layout_checked a code entry cx prefix fs tail :
  code = graph_code prefix fs tail ->
  (exists f, In f fs /\ frag_name f = entry /\ frag_start f = starts) ->
  unshadowed prefix fs ->
  (forall f, In f fs -> opens_fragment f) ->
  proves_layout a code cx fs fs ->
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


(** A graph whose fragments all end with explicit
    transfers or a halt needs no fallthrough proofs. *)
Theorem graph_checked a code entry cx prefix fs tail :
  code = graph_code prefix fs tail ->
  (exists f, In f fs /\ frag_name f = entry /\ frag_start f = starts) ->
  unshadowed prefix fs ->
  (forall f, In f fs -> opens_fragment f) ->
  (forall f, In f fs -> proves_fragment a code cx fs f) ->
  abi_table a code entry cx (graph_table frag_rows prefix fs tail) = true.
Proof.
  intros Layout Entry Names Open Local.
  eapply layout_checked; [exact Layout|exact Entry|exact Names|exact Open|].
  now apply closed_layout.
Qed.
