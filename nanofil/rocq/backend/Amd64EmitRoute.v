(** A jump can expand to several runs of instructions
    separated by local labels. We collect those runs
    into a route. The enclosing block supplies the
    first label, so it can also emit its instructions
    directly before the jump. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory.
From Backend Require Import Asm Plan Layout EmitOps EmitInst Abi Emit Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain
  Amd64Checks Amd64Guarded Amd64LoopGuard Amd64AuditGuard Amd64AuditFindGuard
  Amd64AuditOperand Amd64EmitSpan Amd64AuditArrival Amd64EmitBounds Amd64EmitHalf Amd64EmitPair Amd64EmitLinks
  Amd64EmitGraph Amd64EmitArrival Amd64EmitSequence Amd64EmitLayout
  Amd64AllocatedHome Amd64EmitFrame Amd64EmitBudget Amd64EmitStack RegsProof Amd64EmitHomes Amd64EmitSetup Amd64EmitSaves Amd64EmitHeader Amd64EmitInitialize Amd64EmitRestore Amd64EmitExit Amd64EmitFailure Amd64EmitPoll.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Record route := Route {
  first_lines : list line;
  first_rows : list (option knowledge);
  route_labels : list labeled_fragment
}.

Definition route_code r := first_lines r ++ flat_map fragment_code (route_labels r).

Definition label_route name k r :=
  node name k (first_lines r) (first_rows r) :: route_labels r.

Definition straight_route ls rows := Route ls rows [].

Definition before_route ls rows r :=
  Route (ls ++ first_lines r) (rows ++ first_rows r) (route_labels r).

Definition join_routes left name k right :=
  Route (first_lines left) (first_rows left) (route_labels left ++ label_route name k right).

Definition checked_route a code cx table pre r out :=
  sequence_ok a code cx table pre (first_lines r) (first_rows r)
    (next_start (route_labels r) out) /\
  sequence_chain a code cx table (route_labels r) out.

(** ## Recovering the emitted lines

    The route adds a label exactly where the emitter
    does. Its first run, last run or both can be
    empty when the next operation is a fallthrough. *)

Lemma label_route_code name k r :
  flat_map fragment_code (label_route name k r) = label name :: route_code r.
Proof.
  unfold label_route, route_code, node.
  cbn [flat_map fragment_code frag_name frag_body frag_gap app]. now rewrite app_nil_r.
Qed.

Lemma straight_code ls rows : route_code (straight_route ls rows) = ls.
Proof. unfold route_code, straight_route. cbn [first_lines route_labels flat_map]. apply app_nil_r. Qed.

Lemma before_code ls rows r : route_code (before_route ls rows r) = ls ++ route_code r.
Proof. unfold route_code, before_route. cbn [first_lines route_labels]. now rewrite app_assoc. Qed.

Lemma joined_code left name k right :
  route_code (join_routes left name k right) =
    route_code left ++ label name :: route_code right.
Proof.
  unfold route_code at 1 2. cbn [join_routes first_lines route_labels].
  now rewrite flat_map_app, label_route_code, app_assoc.
Qed.

Lemma joined_edges code table left name k right :
  graph_edges code table (route_labels (join_routes left name k right)) ->
  graph_edges code table (route_labels left) /\
  checked_edge weaker table k (label_pc code name) = true /\
  graph_edges code table (route_labels right).
Proof.
  cbn [join_routes route_labels]. intro Links. split.
  - intros f Hit. apply Links. apply in_or_app. now left.
  - split.
    + apply (Links (node name k (first_lines right) (first_rows right))).
      apply in_or_app. right. now left.
    + intros f Hit. apply Links. apply in_or_app. right. now right.
Qed.

(** ## Composing the proofs

    A proof of one route needs to know only the facts
    at its next label. At a local label, we check any
    incoming branch and the fallthrough against the
    same requirements. *)

Section Connect.
Context (a : call_bounds) (code : list line) (cx : ctx) (table : list (option knowledge)).

Lemma route_checked name k r out :
  checked_route a code cx table k r out ->
  sequence_chain a code cx table (label_route name k r) out.
Proof. intros [First Tail]. now apply start_node. Qed.

Lemma route_straight pre ls rows out :
  sequence_ok a code cx table pre ls rows out ->
  checked_route a code cx table pre (straight_route ls rows) out.
Proof. intro Run. exact (conj Run I). Qed.

Lemma route_enter pre r out incoming :
  checked_route a code cx table pre r out -> weaker incoming pre = true ->
  checked_route a code cx table incoming r out.
Proof.
  intros [First Tail] Extra. split; [|exact Tail].
  exact (sequence_enter _ _ _ _ _ _ _ _ _ First Extra).
Qed.

Lemma route_before pre ls rows mid r out :
  sequence_ok a code cx table pre ls rows (Some mid) ->
  checked_route a code cx table mid r out ->
  checked_route a code cx table pre (before_route ls rows r) out.
Proof.
  intros Enter [First Tail]. split; [|exact Tail].
  exact (sequence_join _ _ _ _ _ _ _ _ _ _ _ Enter First).
Qed.

Lemma route_join pre left name k right out :
  checked_route a code cx table pre left (Some k) ->
  checked_route a code cx table k right out ->
  checked_route a code cx table pre (join_routes left name k right) out.
Proof.
  intros [Start Tail] Rest. unfold checked_route. cbn [join_routes first_lines first_rows route_labels].
  rewrite next_append, chain_append. split; [exact Start|].
  split; [exact Tail|now apply route_checked].
Qed.

End Connect.
