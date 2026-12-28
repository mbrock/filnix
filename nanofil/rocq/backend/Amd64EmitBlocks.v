(** We assemble the certificate in the order that
    the register emitter lays out the blocks. A
    block proof supplies rows and local labels for
    the instructions between its label and its jump.
    We generate the rows for the jump using the
    actual next block. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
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
  Amd64AllocatedHome Amd64EmitFrame Amd64EmitBudget Amd64EmitStack RegsProof Amd64EmitHomes Amd64EmitSetup Amd64EmitSaves Amd64EmitHeader Amd64EmitInitialize Amd64EmitRestore Amd64EmitExit Amd64EmitFailure Amd64EmitPoll Amd64EmitRoute Amd64EmitJump Amd64EmitDestination Amd64EmitConditional Amd64EmitJumpRoute
  Amd64StaticUsesLines Amd64EmitBlock Amd64EmitSafety Amd64EmitInline.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Record block_producer := BlockProducer {
  starts_block : name -> knowledge;
  before_jump : eblock -> knowledge;
  produce_insts : eblock -> list inline_part
}.

Definition block_route rc gen eb next :=
  prepend_parts (rc_cx rc) (eb_label eb) (produce_insts gen eb)
    (jump_route rc (eb_label eb) next (eb_jump eb) (before_jump gen eb) (starts_block gen)).

Definition labeled_block rc gen eb rest :=
  label_route (block_label (rc_cx rc) (eb_label eb)) (starts_block gen (eb_label eb))
    (block_route rc gen eb (following rest)).

Fixpoint block_nodes rc gen ebs :=
  match ebs with
  | [] => []
  | eb :: rest => labeled_block rc gen eb rest ++ block_nodes rc gen rest
  end.

(** ## The listing and its labels

    Every input block gives one named label and
    possibly some local ones. Looking up the first
    label gives the required state of the block, even
    when its entire body falls through. *)

Definition body_matches rc gen eb :=
  inline_code (rc_cx rc) (eb_label eb) (produce_insts gen eb) = block_instructions rc eb.

Lemma labeled_code rc gen eb rest :
  body_matches rc gen eb ->
  no_phis (rc_cx rc) -> simple_jump rc (eb_jump eb) ->
  flat_map fragment_code (labeled_block rc gen eb rest) = emitted_block rc eb rest.
Proof.
  intros Body Empty Simple. unfold labeled_block, block_route, body_matches in *.
  now rewrite label_route_code, prepend_code, Body, jump_code.
Qed.

Lemma block_listing rc gen ebs :
  (forall eb, In eb ebs -> body_matches rc gen eb) ->
  no_phis (rc_cx rc) ->
  (forall eb, In eb ebs -> simple_jump rc (eb_jump eb)) ->
  flat_map fragment_code (block_nodes rc gen ebs) = reblocks_lines_acc rc ebs [].
Proof.
  induction ebs as [|eb rest IH]; [reflexivity|]. intros Bodies Empty All.
  cbn [block_nodes]. rewrite flat_map_app, emitted_cons, labeled_code;
    [|apply Bodies; now left|exact Empty|apply All; now left].
  rewrite IH; [reflexivity| |exact Empty|].
  - intros b Here. apply Bodies. now right.
  - intros b Here. apply All. now right.
Qed.

Lemma first_block_start rc gen eb rest out :
  next_start (block_nodes rc gen (eb :: rest)) out = Some (starts_block gen (eb_label eb)).
Proof. reflexivity. Qed.

Lemma block_target rc gen ebs code table :
  graph_edges code table (block_nodes rc gen ebs) ->
  forall l, In l (map eb_label ebs) ->
    checked_edge weaker table (starts_block gen l) (label_pc code (block_label (rc_cx rc) l)) = true.
Proof.
  induction ebs as [|eb rest IH]; intros Links l Member; [contradiction|].
  destruct Member as [<-|Later].
  - exact (Links _ (or_introl eq_refl)).
  - apply IH; [|exact Later]. intros f Here. apply Links.
    cbn [block_nodes]. apply in_or_app. now right.
Qed.

Lemma node_origin rc gen ebs f :
  In f (block_nodes rc gen ebs) ->
  exists eb rest, In eb ebs /\ In f (labeled_block rc gen eb rest).
Proof.
  induction ebs as [|eb rest IH]; [contradiction|].
  cbn [block_nodes]. intro Here. apply in_app_or in Here as [Local|More].
  - exists eb,rest. split; [now left|exact Local].
  - destruct (IH More) as (b & tail & Member & Hit).
    exists b,tail. split; [now right|exact Hit].
Qed.


(** ## The induction over blocks

    A block proof uses the label at its physical
    successor for fallthrough. Explicit jumps may
    target any label in the graph, including an
    earlier block. The induction therefore needs
    no assumption about the direction of an edge. *)

Definition block_proofs a code table rc gen eb :=
  inline_ok a code (rc_cx rc) table (eb_label eb) (starts_block gen (eb_label eb))
    (produce_insts gen eb) (before_jump gen eb) /\
  forall next out,
    (forall l, next = Some l -> out = Some (starts_block gen l)) ->
    let r := jump_route rc (eb_label eb) next (eb_jump eb) (before_jump gen eb) (starts_block gen) in
    graph_edges code table (route_labels r) ->
    checked_route a code (rc_cx rc) table (before_jump gen eb) r out.

Lemma labeled_checked a code table rc gen eb rest out :
  block_proofs a code table rc gen eb ->
  graph_edges code table (labeled_block rc gen eb rest) ->
  sequence_chain a code (rc_cx rc) table (labeled_block rc gen eb rest)
    (next_start (block_nodes rc gen rest) out).
Proof.
  intros [Body Exit] Links. unfold labeled_block, block_route. apply route_checked.
  apply Body.
  - intros f Here. apply Links. now right.
  - apply Exit.
    + intros l Same. destruct rest as [|b rest]; [discriminate|].
      injection Same as <-. reflexivity.
    + intros g Here. apply Links. right. now apply remaining_labels.
Qed.

Lemma graph_append code table fs gs :
  graph_edges code table (fs ++ gs) <->
    graph_edges code table fs /\ graph_edges code table gs.
Proof.
  split.
  - intro All. split; intros f Here; apply All; apply in_or_app; auto.
  - intros [Left Right] f Here. apply in_app_or in Here as [F|F]; auto.
Qed.

Theorem certified_blocks a code table rc gen ebs out :
  (forall eb, In eb ebs -> block_proofs a code table rc gen eb) ->
  graph_edges code table (block_nodes rc gen ebs) ->
  sequence_chain a code (rc_cx rc) table (block_nodes rc gen ebs) out.
Proof.
  induction ebs as [|eb rest IH]; [intros; exact I|].
  cbn [block_nodes]. intros All Edges. apply graph_append in Edges as [Local Tail].
  apply chain_append. split.
  - apply labeled_checked; [apply All; now left|exact Local].
  - apply IH; [|exact Tail]. intros b Here. apply All. now right.
Qed.
