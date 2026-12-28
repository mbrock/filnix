(** The fixed parts of a function include a prologue,
    a return and a failure handler. We can compute their
    rows locally because they only need the incoming
    facts. This file connects those calculations to the
    checker at any position in a larger listing. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.

Definition local_rows a pre lines :=
  match linear_rows (local_transfer a) 0 pre lines with
  | Some (rows,_) => rows
  | None => []
  end.

Definition reaches a pre lines need :=
  match linear_rows (local_transfer a) 0 pre lines with
  | Some (_,post) => weaker post need
  | None => false
  end.

Lemma reaches_segment a code cx table pc pre lines need :
  reaches a pre lines need = true ->
  segment a code cx table pc pre lines (local_rows a pre lines) (Some need).
Proof.
  unfold reaches, local_rows.
  destruct (linear_rows _ _ _ _) as [[rows post]|] eqn:Run; [|discriminate].
  intro Weaker. eapply segment_weaken; [apply segment_local; exact Run|exact Weaker].
Qed.

(** ## Terminal instructions

    A terminal transfer must itself succeed. Its list
    of outgoing edges must also be empty. We include
    the facts at that instruction as the last row. *)

Definition closing_rows a pre lines :=
  match linear_rows (local_transfer a) 0 pre lines with
  | Some (rows,post) => rows ++ [Some post]
  | None => []
  end.

Definition closes a pre lines last :=
  match linear_rows (local_transfer a) 0 pre lines with
  | Some (_,post) =>
      match line_transfer (local_transfer a) 0 post last with
      | Some (_,[]) => true
      | _ => false
      end
  | None => false
  end.

Lemma closing_segment a code cx table pc pre lines last :
  closes a pre lines last = true ->
  segment a code cx table pc pre (lines ++ [last]) (closing_rows a pre lines) None.
Proof.
  unfold closes, closing_rows.
  destruct (linear_rows _ _ _ _) as [[rows post]|] eqn:Run; [|discriminate].
  destruct (line_transfer _ _ _ _) as [[result [|x xs]]|] eqn:End; try discriminate.
  intros _. eapply segment_join; [exact (segment_local a code cx table pc pre _ _ _ Run)|].
  eapply segment_stop. apply explain_local. exact End.
Qed.
