(** The emitter often places a conditional transfer
    inside a longer sequence. A loop can exit, poll or
    continue directly. We calculate the facts on each
    path before we know the final line numbers, then
    check them against the facts each target requires. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain Amd64EmitPair Amd64EmitLinks Amd64EmitGraph.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.


Lemma local_advance a code cx table pc base pre l next side :
  advance (local_transfer a) base pre l = Some (next,side) ->
  exits_checked weaker table code side = true ->
  segment a code cx table pc pre [l] [Some pre] (Some next).
Proof.
  unfold advance.
  destruct (line_transfer _ _ _ _) as [[k targets]|] eqn:Step; [|discriminate].
  destruct targets as [|[t|] rest]; try discriminate.
  - destruct rest as [|[u|] [|x xs]]; try discriminate. intros One Out.
    injection One as -> <-. cbn [exits_checked forallb] in Out. rewrite andb_true_r in Out.
    eapply segment_test; [apply explain_local; exact Step|exact Out].
  - destruct rest; try discriminate. intros One _. injection One as -> <-.
    apply segment_next, explain_local. exact Step.
Qed.

Lemma local_path a code cx table pc base pre lines rows exits post :
  path_rows (local_transfer a) base pre lines = Some (rows,exits,post) ->
  exits_checked weaker table code exits = true ->
  segment a code cx table pc pre lines rows (Some post).
Proof.
  revert pc base pre rows exits.
  induction lines as [|l lines IH]; intros pc base pre rows exits Made Sides.
  - injection Made as <- <- <-. apply segment_nil.
  - cbn [path_rows] in Made.
    destruct (advance _ _ _ _) as [[k side]|] eqn:One; [|discriminate].
    destruct (path_rows _ _ _ _) as [[[tail out] result]|] eqn:Tail; [|discriminate].
    injection Made as <- <- ->.
    unfold exits_checked in Sides. rewrite forallb_app, andb_true_iff in Sides.
    eapply segment_cons.
    + exact (local_advance a code cx table pc base _ _ _ _ One (proj1 Sides)).
    + exact (IH _ _ _ _ _ Tail (proj2 Sides)).
Qed.


(** ## The target facts

    A proposed destination gives a label and the
    facts required there. Every branch must supply
    one such pair. The final fallthrough has its
    own postcondition. *)

Definition branch_rows a pre lines :=
  match path_rows (local_transfer a) 0 pre lines with
  | Some (rows,_,_) => rows
  | None => []
  end.

Definition supplies_edge targets (edge : string * knowledge) :=
  existsb (fun '(dst,k) => String.eqb (fst edge) dst && weaker (snd edge) k) targets.

Definition branches_to a pre lines targets need :=
  match path_rows (local_transfer a) 0 pre lines with
  | Some (_,exits,post) => forallb (supplies_edge targets) exits && weaker post need
  | None => false
  end.

Theorem branch_segment a code cx table pc pre lines targets need :
  branches_to a pre lines targets need = true ->
  exits_checked weaker table code targets = true ->
  segment a code cx table pc pre lines (branch_rows a pre lines) (Some need).
Proof.
  unfold branches_to, branch_rows.
  destruct (path_rows _ _ _ _) as [[[rows exits] post]|] eqn:Made; [|discriminate].
  rewrite andb_true_iff. intros [All Less] Links.
  eapply segment_weaken; [|exact Less].
  eapply local_path; [exact Made|].
  unfold exits_checked in *. rewrite forallb_forall in *.
  intros [dst k] Here. specialize (All _ Here).
  apply existsb_exists in All as ([name wanted] & Member & OK).
  cbn [fst snd] in OK. apply andb_true_iff in OK as [Name Strong].
  apply String.eqb_eq in Name. subst name.
  exact (stronger_edge _ _ _ _ Strong (Links _ Member)).
Qed.
