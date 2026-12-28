(** The compiler can compose a certificate one instruction
    sequence at a time. Each sequence takes the facts it
    needs and offers facts to the next sequence. A branch
    must also justify the row at its target, and a return
    has no continuation. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.

Definition joins table pc (out : option knowledge) :=
  match out with
  | Some k => checked_edge weaker table k (Some pc) = true
  | None => True
  end.

Definition segment a code cx table pc pre lines rows out :=
  List.length rows = List.length lines /\
  (placed code pc lines -> placed table pc rows ->
   joins table (pc + List.length lines) out ->
   checked_edge weaker table pre (Some pc) = true /\
   check_rows code weaker (abi_transfer a code cx) table pc rows = true).

(** ## Concatenation

    The rows must occupy the same interval as the code.
    We first check the second segment and use its entry
    edge as the continuation of the first one. *)

Section Chains.
Context (a : call_bounds) (code : list line) (cx : ctx) (table : list (option knowledge)).

Lemma segment_nil pc k :
  segment a code cx table pc k [] [] (Some k).
Proof.
  split; [reflexivity|]. intros _ _ Edge. rewrite Nat.add_0_r in Edge. now split.
Qed.

Lemma segment_join pc pre xs rows mid ys more out :
  segment a code cx table pc pre xs rows (Some mid) ->
  segment a code cx table (pc + List.length xs) mid ys more out ->
  segment a code cx table pc pre (xs ++ ys) (rows ++ more) out.
Proof.
  intros [Left First] [Right Second]. split.
  - now rewrite !length_app, Left, Right.
  - rewrite !placed_append, Left, length_app, Nat.add_assoc.
    intros [X Y] [U V] Exit.
    destruct (Second Y V Exit) as [Edge Tail].
    destruct (First X U Edge) as [Start Head]. split; [exact Start|].
    now rewrite fragment_split, Left, Head, Tail.
Qed.

Lemma segment_weaken pc pre xs rows post less :
  segment a code cx table pc pre xs rows (Some post) ->
  weaker post less = true ->
  segment a code cx table pc pre xs rows (Some less).
Proof.
  intros [Len Run] Drop. split; [assumption|].
  intros X U Exit. exact (Run X U (stronger_edge _ _ _ _ Drop Exit)).
Qed.

(** ## Individual lines

    The local proof can discard extra information about
    the result of a transfer. We check the required facts
    separately on every outgoing edge. *)

Lemma segment_one pc pre l post targets out :
  explains a code cx pc pre l post targets ->
  (joins table (S pc) out ->
   forall dst, In dst targets -> checked_edge weaker table post (next_pc code pc dst) = true) ->
  segment a code cx table pc pre [l] [Some pre] out.
Proof.
  intros (actual & Step & Strong) Edges. split; [reflexivity|].
  intros [Here _] [Row _] Exit. cbn [List.length] in Exit. rewrite Nat.add_1_r in Exit.
  split.
  - unfold checked_edge. rewrite Row. apply self_edge.
  - assert (Check : certified_line code weaker (abi_transfer a code cx) table pc pre = true).
    { unfold certified_line. rewrite Here, Step. apply forallb_forall.
      intros dst At. eapply stronger_edge; [exact Strong|now apply Edges]. }
    cbn [check_rows]. now rewrite Check.
Qed.

Lemma segment_next pc pre l post :
  explains a code cx pc pre l post [None] ->
  segment a code cx table pc pre [l] [Some pre] (Some post).
Proof.
  intro Step. eapply segment_one; [exact Step|].
  intros Exit dst [<-|[]]. exact Exit.
Qed.

Lemma segment_test pc pre l post label :
  explains a code cx pc pre l post [Some label;None] ->
  checked_edge weaker table post (label_pc code label) = true ->
  segment a code cx table pc pre [l] [Some pre] (Some post).
Proof.
  intros Step Target. eapply segment_one; [exact Step|].
  intros Exit dst [<-|[<-|[]]]; [exact Target|exact Exit].
Qed.

Lemma segment_stop pc pre l post :
  explains a code cx pc pre l post [] ->
  segment a code cx table pc pre [l] [Some pre] None.
Proof.
  intro Step. eapply segment_one; [exact Step|]. intros _ dst [].
Qed.

Lemma segment_cons pc pre l mid xs rows out :
  segment a code cx table pc pre [l] [Some pre] (Some mid) ->
  segment a code cx table (S pc) mid xs rows out ->
  segment a code cx table pc pre (l :: xs) (Some pre :: rows) out.
Proof.
  intros First Rest.
  apply (segment_join pc pre [l] [Some pre] mid xs rows out First).
  cbn [List.length]. now rewrite Nat.add_1_r.
Qed.

(** ## Computing the rows of a straight sequence

    The local transfer ignores the line number. We can
    therefore compute the rows before we know where
    the sequence will be placed. The checker still uses
    the true position to justify each instruction. *)

Lemma segment_local pc pre lines rows post :
  linear_rows (local_transfer a) 0 pre lines = Some (rows,post) ->
  segment a code cx table pc pre lines rows (Some post).
Proof.
  generalize 0. revert pc pre rows.
  induction lines as [|l lines IH]; intros pc pre rows base Made.
  - injection Made as <- <-. apply segment_nil.
  - cbn [linear_rows] in Made.
    destruct (line_transfer _ _ _ _) as [[k [|[t|] [|x rest]]]|] eqn:Step; try discriminate.
    destruct (linear_rows _ _ _ _) as [[tail result]|] eqn:Tail; [|discriminate].
    injection Made as <- ->. eapply segment_cons.
    + apply segment_next, explain_local. exact Step.
    + exact (IH _ _ _ _ Tail).
Qed.

Lemma segment_path pc pre lines rows exits post :
  path_rows (abi_transfer a code cx) pc pre lines = Some (rows,exits,post) ->
  exits_checked weaker table code exits = true ->
  segment a code cx table pc pre lines rows (Some post).
Proof.
  intros Made Sides. split.
  - revert pc pre rows exits Made Sides.
    induction lines as [|l lines IH]; intros pc pre rows exits Made Sides.
    + injection Made as <- <- <-. reflexivity.
    + cbn [path_rows] in Made.
      destruct (advance _ _ _ _) as [[k side]|]; [|discriminate].
      destruct (path_rows _ _ _ _) as [[[tail out] result]|] eqn:Tail; [|discriminate].
      injection Made as <- <- ->. cbn [List.length]. f_equal.
      unfold exits_checked in Sides. rewrite forallb_app, andb_true_iff in Sides.
      exact (IH _ _ _ _ Tail (proj2 Sides)).
  - intros Code Rows Exit.
    exact (proj2 (path_checked _ _ _ _ _ _ _ _ _ _ self_edge Made Code Rows Sides Exit)).
Qed.
End Chains.
