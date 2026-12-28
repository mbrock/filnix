(** Many functions have a normal return and one bounds
    failure handler. We join certificates for these two
    paths. The checker uses the labels of the full listing
    to resolve the entry and every branch to the handler. *)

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

Definition blanks (lines : list line) := repeat (@None knowledge) (List.length lines).

Definition pair_rows prefix body gap handler tail :=
  blanks prefix ++ body ++ blanks gap ++ handler ++ blanks tail.

Lemma blanks_length lines : List.length (blanks lines) = List.length lines.
Proof. unfold blanks. apply repeat_length. Qed.

Lemma blanks_checked code step table pc lines :
  check_rows code weaker step table pc (blanks lines) = true.
Proof.
  unfold blanks. generalize (List.length lines) as count. intro count.
  revert pc. induction count; intros; [reflexivity|apply IHcount].
Qed.

Lemma second_placed {A} (prefix body gap handler tail : list A) :
  placed (prefix ++ body ++ gap ++ handler ++ tail)
    (List.length prefix + List.length body + List.length gap) handler.
Proof.
  pose proof (placed_slice (prefix ++ body ++ gap) handler tail) as Seen.
  now rewrite !length_app, Nat.add_assoc, <- !app_assoc in Seen.
Qed.

(** ## Checking the two paths

    We check the handler first. Every edge from the body
    to the handler must supply its entry facts. Unoccupied
    rows can cover directives and unreachable code, since
    a checked edge cannot lead to an unoccupied row. *)

Theorem pair_checked a code cx entry fail prefix body gap handler tail rows more need :
  code = prefix ++ body ++ gap ++ handler ++ tail ->
  label_pc code entry = Some (List.length prefix) ->
  let target := List.length prefix + List.length body + List.length gap in
  label_pc code fail = Some target ->
  List.length rows = List.length body ->
  let table := pair_rows prefix rows gap more tail in
  segment a code cx table target need handler more None ->
  (checked_edge weaker table need (label_pc code fail) = true ->
    segment a code cx table (List.length prefix) starts body rows None) ->
  abi_table a code entry cx table = true.
Proof.
  intros Layout Entry target Label Size table [Length Back] Front.
  assert (Placed : placed code target handler).
  { rewrite Layout. apply second_placed. }
  assert (Proposal : placed table target more).
  { unfold table, target, pair_rows. rewrite <- Size.
    rewrite <- (blanks_length prefix), <- (blanks_length gap). apply second_placed. }
  destruct (Back Placed Proposal I) as [Edge Checked].
  rewrite Label in Front. destruct (Front Edge) as [_ Body].
  assert (Run : placed code (List.length prefix) body).
  { rewrite Layout. apply placed_slice. }
  assert (Rows : placed table (List.length prefix) rows).
  { unfold table, pair_rows. rewrite <- (blanks_length prefix). apply placed_slice. }
  destruct (Body Run Rows I) as [Enter Main].
  unfold abi_table, check_control. rewrite Entry, Enter.
  assert (Equal : List.length code = List.length table).
  { unfold table, pair_rows. rewrite Layout, !length_app, !blanks_length, Size, Length.
    reflexivity. }
  rewrite Equal, Nat.eqb_refl. cbn [andb].
  unfold table at 2. unfold pair_rows.
  rewrite !fragment_split, !blanks_checked, !blanks_length.
  cbn [andb Nat.add]. rewrite Main, Size. fold target. rewrite Checked. reflexivity.
Qed.

(** ## Locating the handler

    The lookup stops at the first matching label. We
    only need to exclude that label from the earlier
    code. Other labels and the data after the handler
    do not affect its position. *)

Definition skips_label target lines :=
  forallb (fun l => match seek target l with Some _ => true | None => false end) lines.

Lemma skips_app target xs ys :
  skips_label target (xs ++ ys) = (skips_label target xs && skips_label target ys).
Proof. apply forallb_app. Qed.

Lemma first_label target before after :
  skips_label target before = true ->
  label_pc (before ++ label target :: after) target = Some (S (List.length before)).
Proof.
  unfold skips_label. induction before as [|l before IH].
  - intros _. cbn [app List.length label_pc label seek]. now rewrite String.eqb_refl.
  - cbn [forallb label_pc app List.length]. rewrite andb_true_iff.
    intros [Miss Tail]. destruct (seek target l); [|discriminate].
    now rewrite (IH Tail).
Qed.


(** ## Reading the size from the proof of the body

    The proof of a segment already gives one row per
    line. If it works for any table that accepts the
    failure edge, the size follows by putting the
    handler's entry facts at the target. We then apply
    the same proof to the actual table. *)

Lemma edge_witness k pc :
  exists table, checked_edge weaker table k (Some pc) = true.
Proof.
  exists (repeat (Some k) (S pc)). unfold checked_edge.
  rewrite nth_error_repeat by lia. apply self_edge.
Qed.

Theorem pair_from_segments a code cx entry fail prefix body gap handler tail rows more need :
  code = prefix ++ body ++ gap ++ handler ++ tail ->
  label_pc code entry = Some (List.length prefix) ->
  let target := List.length prefix + List.length body + List.length gap in
  label_pc code fail = Some target ->
  (forall table, segment a code cx table target need handler more None) ->
  (forall table, checked_edge weaker table need (label_pc code fail) = true ->
    segment a code cx table (List.length prefix) starts body rows None) ->
  abi_table a code entry cx (pair_rows prefix rows gap more tail) = true.
Proof.
  intros Layout Entry target Label Back Front.
  destruct (edge_witness need target) as (sample & Accept).
  rewrite <- Label in Accept.
  exact (pair_checked _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Entry Label
    (proj1 (Front _ Accept)) (Back _) (Front _)).
Qed.
