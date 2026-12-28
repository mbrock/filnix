(** A compiler can state the facts that must hold at each
    label before it fills in the rows for the instructions.
    This file locates those facts in the table for the
    assembled listing. An edge can point forward or back,
    and the checker always uses the first matching label. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain Amd64EmitPair.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.


Record labeled_fragment := Fragment {
  frag_name : string;
  frag_start : knowledge;
  frag_body : list line;
  frag_rows : list (option knowledge);
  frag_gap : list line
}.

Definition fragment_code f := label (frag_name f) :: frag_body f ++ frag_gap f.

(** A fallthrough executes the label. A jump starts
    on the next line. We assign the same
    facts to both positions so either route can enter. *)
Definition fragment_rows (supply : labeled_fragment -> list (option knowledge)) f :=
  Some (frag_start f) :: supply f ++ blanks (frag_gap f).

Definition graph_code prefix fs tail :=
  prefix ++ flat_map fragment_code fs ++ tail.

Definition graph_table supply prefix fs tail :=
  blanks prefix ++ flat_map (fragment_rows supply) fs ++ blanks tail.

Definition graph_edges code table fs :=
  forall f, In f fs ->
    checked_edge weaker table (frag_start f) (label_pc code (frag_name f)) = true.

(** ## Resolving labels

    The lookup can skip any prefix without a matching
    label if its rows have the same length. When a name
    occurs twice the first occurrence wins, so both
    occurrences must ask for the same facts. *)

Lemma edge_skip target k before rows code table :
  skips_label target before = true ->
  List.length rows = List.length before ->
  checked_edge weaker (rows ++ table) k (label_pc (before ++ code) target) =
  checked_edge weaker table k (label_pc code target).
Proof.
  revert rows. induction before as [|l before IH]; intros [|r rows] Skip Size;
    try discriminate; [reflexivity|].
  cbn [skips_label forallb] in Skip.
  apply andb_true_iff in Skip as [Miss Rest].
  cbn [app label_pc]. destruct (seek target l); [|discriminate].
  replace (checked_edge weaker table k (label_pc code target)) with
    (checked_edge weaker (rows ++ table) k (label_pc (before ++ code) target)).
  - now destruct (label_pc (before ++ code) target).
  - apply IH; [exact Rest|now injection Size].
Qed.

Definition announces supply f :=
  List.length (supply f) = List.length (frag_body f) /\
  hd_error (supply f) = Some (Some (frag_start f)).

Definition unshadowed prefix fs :=
  forall target, In target fs ->
    skips_label (frag_name target) prefix = true /\
    forall f, In f fs ->
      (frag_name f = frag_name target -> frag_start f = frag_start target) /\
      skips_label (frag_name target) (frag_body f ++ frag_gap f) = true.


Lemma find_fragment supply fs after extra target :
  (forall f, In f fs -> announces supply f) ->
  (forall f, In f fs ->
      (frag_name f = frag_name target -> frag_start f = frag_start target) /\
      skips_label (frag_name target) (frag_body f ++ frag_gap f) = true) ->
  In target fs ->
  checked_edge weaker (flat_map (fragment_rows supply) fs ++ extra) (frag_start target)
    (label_pc (flat_map fragment_code fs ++ after) (frag_name target)) = true.
Proof.
  induction fs as [|f fs IH]; intros Sizes Fresh Member; [contradiction|].
  destruct (Sizes f (or_introl eq_refl)) as [Length First].
  destruct (Fresh f (or_introl eq_refl)) as [Same Skip].
  cbn [flat_map]. rewrite <- !app_assoc.
  destruct (String.eqb (frag_name f) (frag_name target)) eqn:Match.
  - cbn [fragment_code fragment_rows app label_pc label seek]. rewrite Match.
    apply String.eqb_eq in Match. rewrite <- (Same Match).
    destruct (supply f) as [|row rows]; [discriminate|].
    injection First as ->. apply self_edge.
  - assert (Later : In target fs).
    { destruct Member as [->|Later]; [now rewrite String.eqb_refl in Match|exact Later]. }
    unfold fragment_code, fragment_rows at 1.
    rewrite (edge_skip _ _ (label (frag_name f) :: frag_body f ++ frag_gap f)
      (Some (frag_start f) :: supply f ++ blanks (frag_gap f))).
    + apply IH; [intros g InG; apply Sizes|intros g InG; apply Fresh|assumption]; now right.
    + cbn [skips_label forallb label seek]. rewrite Match. exact Skip.
    + cbn [List.length]. now rewrite !length_app, blanks_length, Length.
Qed.

Theorem links_of_fragments supply prefix fs tail :
  unshadowed prefix fs ->
  (forall f, In f fs -> announces supply f) ->
  graph_edges (graph_code prefix fs tail) (graph_table supply prefix fs tail) fs.
Proof.
  intros Names Sizes target Member. destruct (Names _ Member) as [Prefix Fresh].
  unfold graph_code, graph_table. rewrite edge_skip by (try apply blanks_length; exact Prefix).
  now apply find_fragment.
Qed.


(** ## A table with only entry facts

    We can establish all the edges even before we know
    that each segment supplies exactly one row per line.
    We fill the interior with empty rows and leave the
    first row available for the promised facts. *)

Definition anchors f :=
  Some (frag_start f) :: blanks (tl (frag_body f)).

Lemma initial_links prefix fs tail :
  unshadowed prefix fs ->
  (forall f, In f fs -> frag_body f <> []) ->
  graph_edges (graph_code prefix fs tail) (graph_table anchors prefix fs tail) fs.
Proof.
  intros Names Bodies. apply links_of_fragments; [assumption|].
  intros f Member. specialize (Bodies _ Member). unfold announces, anchors.
  destruct (frag_body f) as [|l ls]; [contradiction|].
  cbn [List.length tl]. now rewrite blanks_length.
Qed.
