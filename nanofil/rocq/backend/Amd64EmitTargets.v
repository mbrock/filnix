(** We prove a sufficient test for the names in
    an assembly graph. Each entry must have a
    distinct label. The code between entries can
    contain other labels as long as it does not
    define any of the entry names. This separates
    fixed control flow from variable length bodies. *)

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


Fixpoint distinct_entries (fs : list labeled_fragment) :=
  match fs with
  | [] => true
  | f :: rest =>
    negb (existsb (String.eqb (frag_name f)) (map frag_name rest)) &&
      distinct_entries rest
  end.

Definition skips_entries fs body :=
  forallb (fun name => skips_label name body) (map frag_name fs).

Lemma same_entry fs f g :
  distinct_entries fs = true ->
  In f fs -> In g fs -> frag_name f = frag_name g -> f = g.
Proof.
  induction fs as [|h fs IH]; [contradiction|].
  cbn [distinct_entries]. rewrite andb_true_iff, negb_true_iff.
  intros [Fresh Rest] [<-|F] [<-|G] Same; [reflexivity| | |eauto].
  - assert (Used : existsb (String.eqb (frag_name h)) (map frag_name fs) = true).
    { apply existsb_exists. exists (frag_name g). split; [now apply in_map|now apply String.eqb_eq]. }
    congruence.
  - assert (Used : existsb (String.eqb (frag_name h)) (map frag_name fs) = true).
    { apply existsb_exists. exists (frag_name f). split; [now apply in_map|].
      apply String.eqb_eq. now symmetry. }
    congruence.
Qed.

Lemma skips_member fs target body :
  In target fs -> skips_entries fs body = true ->
  skips_label (frag_name target) body = true.
Proof.
  intro Found. unfold skips_entries. rewrite forallb_forall.
  intro All. now apply All, in_map.
Qed.

Theorem unique_entries prefix fs :
  distinct_entries fs = true ->
  skips_entries fs prefix = true ->
  (forall f, In f fs -> skips_entries fs (frag_body f ++ frag_gap f) = true) ->
  unshadowed prefix fs.
Proof.
  intros Distinct Header Bodies target InGraph.
  split; [exact (skips_member _ _ _ InGraph Header)|].
  intros f Member. split.
  - intro Same. now rewrite (same_entry fs f target Distinct Member InGraph Same).
  - exact (skips_member _ _ _ InGraph (Bodies f Member)).
Qed.


Example branch_into_body f lines :
  skips_entries [f] (label (frag_name f) :: lines) = false.
Proof.
  cbn [skips_entries forallb map skips_label seek label]. now rewrite String.eqb_refl.
Qed.
