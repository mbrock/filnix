(** We take an arbitrary list of instructions after register
    allocation. For a sequence of word loads and stores, the
    producer uses the allocator's choice of address register
    and the displacement in the plan to build each row.

    The proof states what must already be known on entry.
    Every operand needs an earlier permission. Loads can use
    different destinations as long as they leave the facts
    needed by the sequence intact. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI Amd64AuditABIRun
  Amd64AllocatedHome Amd64EmitLinear Amd64EmitReuse Amd64AuditWords Amd64EmitStable Amd64EmitTable Amd64Survives.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.

Inductive supported_word rc k : einst -> Prop :=
| SupportedWord i need p off value src home :
    nm_find p (rc_reg rc) = Some src ->
    nm_find value (rc_reg rc) = Some home ->
    fits_signed S32 off = true ->
    covers_word k src off need ->
    stable_words k need home ->
    supported_word rc k (word_site i need p off value).

Definition word_address rc ei :=
  match ei with
  | EPlain _ (PInst (FReused (ALoad _ L LdL off (AtValue (Tmp p)))))
  | EPlain _ (PInst (FReused (AStore Wl off (Tmp _) (AtValue (Tmp p))))) =>
      option_map (fun src => (src,off)) (nm_find p (rc_reg rc))
  | _ => None
  end.

Fixpoint certify_words a code cx rc pc k eis :=
  match eis with
  | [] => Some []
  | ei :: rest =>
      match word_address rc ei with
      | None => None
      | Some (src,off) =>
          option_map (app (word_rows a code cx pc k src off))
            (certify_words a code cx rc (pc+2) k rest)
      end
  end.

(** ## The boundary of a sequence

    A continuation can ask for fewer facts than the
    sequence provides. We check the edge to that continuation
    once and discharge all the internal edges by induction. *)

Definition carries a code cx pc k lines rows :=
  List.length rows = List.length lines /\
  forall table,
    placed code pc lines -> placed table pc rows ->
    checked_edge weaker table k (Some (pc + List.length lines)) = true ->
    checked_edge weaker table k (Some pc) = true /\
    check_rows code weaker (abi_transfer a code cx) table pc rows = true.

Lemma words_compose a code cx rc b pc k eis :
  Forall (supported_word rc k) eis ->
  exists rows, certify_words a code cx rc pc k eis = Some rows /\
    carries a code cx pc k (flat_map (reinst_lines rc b) eis) rows.
Proof.
  intro Supported. revert pc.
  induction Supported as [|ei rest One _ IH]; intro pc.
  - exists []. split; [reflexivity|]. split; [reflexivity|].
    intros table _ _ Exit. now rewrite Nat.add_0_r in Exit.
  - destruct One as [i need p off value src home Pointer Value Fits Cover Stable].
    destruct (IH (pc+2)) as (rows & Produced & Length & Tail).
    set (ei := word_site i need p off value).
    assert (Address : word_address rc ei = Some (src,off)).
    { destruct need; cbn [ei word_site word_access word_address]; now rewrite Pointer. }
    assert (Width : List.length (reinst_lines rc b ei) = 2).
    { unfold ei. now rewrite (selected_word _ _ _ _ _ _ _ _ _ Pointer Value). }
    exists (word_rows a code cx pc k src off ++ rows). split.
    + cbn [certify_words]. rewrite Address, Produced. reflexivity.
    + cbn [flat_map]. split.
      * now rewrite !length_app, Length, Width.
      * intros table InCode InTable Next.
        rewrite placed_append, Width in InCode.
        apply placed_append in InTable.
        rewrite length_app, Width, Nat.add_assoc in Next.
        destruct (Tail table (proj2 InCode) (proj2 InTable) Next) as [Edge Checked].
        destruct (word_edges a code cx table rc b i need p off value src home pc k
          Pointer Value Fits Cover Stable (proj1 InCode) (proj1 InTable) Edge)
          as [Start First].
        split; [exact Start|]. rewrite fragment_split, First. exact Checked.
Qed.

Theorem emitted_words a code cx rc b pc k eis :
  Forall (supported_word rc k) eis ->
  exists rows, certify_words a code cx rc pc k eis = Some rows /\
    carries a code cx pc k (reinsts_lines_acc rc b eis []) rows.
Proof.
  rewrite Amd64Survives.instruction_lines.
  exact (words_compose a code cx rc b pc k eis).
Qed.
