(** We connect the two validators at every branch.
    IR validation supplies a target block and the
    permissions needed there. Register validation
    keeps the address live when that block needs it,
    including on a path through a [[poll]]. *)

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
  Amd64AllocatedHome Amd64EmitFrame Amd64EmitBudget Amd64EmitStack RegsProof Amd64EmitHomes Amd64EmitSetup Amd64EmitSaves Amd64EmitHeader Amd64EmitInitialize Amd64EmitRestore Amd64EmitExit Amd64EmitFailure Amd64EmitPoll Amd64EmitRoute Amd64EmitJump Amd64EmitDestination Amd64EmitConditional Amd64EmitOperand Amd64EmitJumpRoute
  Amd64EmitEdges Amd64EmitLiveness Amd64EmitAllocation Amd64Survives Amd64AuditInterface
  Amd64WordSubset Amd64WordEvidence Amd64WordSelection Amd64WordContract Amd64WordState
  Amd64WordBudget Amd64WordBody Amd64WordIncoming Amd64StaticUsesLines Amd64AllocatedCollision.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


(** ## The selected graph

    The selected blocks still have the names and
    successors of the source blocks. Validation rules
    out an empty function and a missing target. The
    entry can only rely on facts from the prologue. *)

Record ready_blocks md f p pl rc tm rm : Prop := {
  checked_body : ready_body md f p pl rc tm rm;
  entry_convention : word_entry p f (entry_plan f pl);
  empty_edges : no_phis (rc_cx rc);
  plan_labels : map eb_label (allocated_blocks pl) = map pb_label (pl_blocks pl);
  unique_labels : no_dups (map eb_label (allocated_blocks pl)) = true;
  initial_block : exists eb rest, allocated_blocks pl = eb :: rest /\
    block_claims (body_context_for md f p pl tm rm) (eb_label eb) = [];
  standard_jump : forall eb, In eb (allocated_blocks pl) -> simple_jump rc (eb_jump eb);
  known_target : forall eb t, In eb (allocated_blocks pl) ->
    In t (ejump_targets (eb_jump eb)) ->
    In (edge_label t) (map eb_label (allocated_blocks pl))
}.

Lemma entry_claims md f p pl tm rm :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  Forall2 (selected_block md f p pl) (fn_blocks f) (allocated_blocks pl) ->
  exists eb rest, allocated_blocks pl = eb :: rest /\
    block_claims (body_context_for md f p pl tm rm) (eb_label eb) = [].
Proof.
  intros Valid Fn Sub Blocks.
  destruct (validated_entry _ _ Valid Fn) as (b & bs & First & _).
  pose proof (proj1 (validated_entries _ _ _ Valid Fn Sub) _ _ First) as Empty.
  rewrite First in Blocks. inversion Blocks as [|? eb ? rest Pair _]; subst.
  exists eb,rest. split; [reflexivity|]. rewrite (proj1 Pair).
  cbn [body_context_for block_claims]. unfold native_facts.
  now rewrite Empty, (inherited_entry _ _ _ _ Valid Fn First).
Qed.

Lemma placed_operand f p rc v :
  word_layout f p rc -> scalar_operand f v -> has_operand rc v.
Proof.
  intros Layout Use. destruct v as [x| |]; [exact (scalar_home _ _ _ Layout x Use)|exact I|contradiction].
Qed.

Lemma selected_jump md f p pl rc b eb :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  word_layout f p rc ->
  In b (fn_blocks f) -> selected_block md f p pl b eb -> simple_jump rc (eb_jump eb).
Proof.
  intros Valid Fn Sub Layout Member (_ & _ & Jump & _).
  pose proof (proj2 (proj2 Sub)) as Blocks.
  apply Forall_forall with (x := b) in Blocks; [|exact Member].
  destruct Blocks as [_ [_ Supported]]. rewrite Jump.
  destruct (b_jump b) as [t|v yes no|v| | |] eqn:Op; try contradiction.
  - constructor.
  - apply SimpleBranch. exact (placed_operand _ _ _ _ Layout (scalar_branch _ _ _ _ _ _ Valid Fn Member Op)).
  - destruct (scalar_return _ _ _ _ _ Valid Fn Sub Member Op) as (k & Ret & Kind & Value).
    rewrite Ret. apply SimpleValue; [exact Kind|exact (placed_operand _ _ _ _ Layout Value)].
  - constructor.
Qed.

Theorem validated_blocks_ready md f p sy pl tm cm ns count rm framed :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  fits_budget f -> lower_function sy f = Some pl -> numbering f = (tm,cm,ns,count) ->
  valid_alloc cm (parameters f tm) (numbered_blocks pl tm) rm = true ->
  ready_blocks md f p pl (assigned_context sy f pl (rev' ns) cm rm framed) tm rm.
Proof.
  intros Valid Fn Sub Fits Lower Numbers Alloc.
  pose proof (validated_body _ _ _ _ _ _ _ _ _ _ framed Valid Fn Sub Fits Lower Numbers Alloc) as Body.
  pose proof (assigned_words _ _ _ _ _ _ _ Body) as Assigned.
  pose proof (chosen_blocks _ _ _ _ _ _ _ Body) as Blocks.
  destruct (word_labels _ _ _ _ _ Valid Fn Sub Lower) as (Labels & Plan & Unique & Phis).
  constructor.
  - exact Body.
  - exact (validated_entry_plan _ _ _ _ _ Valid Fn Sub Lower).
  - exact (empty_phis _ _ (table_blocks _ _ _ _ _ _ Assigned) Phis).
  - now rewrite Labels, Plan.
  - exact Unique.
  - exact (entry_claims _ _ _ _ _ _ Valid Fn Sub Blocks).
  - intros eb Here. destruct (paired_source _ _ _ _ Blocks Here) as (b & Member & Selected).
    exact (selected_jump _ _ _ _ _ _ _ Valid Fn Sub
      (ready_layout _ _ _ _ _ _ Assigned) Member Selected).
  - intros eb t Here Edge. destruct (paired_source _ _ _ _ Blocks Here) as (b & Member & Selected).
    rewrite (selected_targets _ _ _ _ _ _ Selected) in Edge.
    destruct (validated_successor _ _ _ _ Valid Fn Member Edge) as (dest & Found & At).
    rewrite Labels, <- At. now apply in_map.
Qed.


(** ## The address and claims at a successor

    The branch starts with the union of the claims
    needed by its arms. After choosing an arm we can
    discard the other claims. Liveness determines
    whether the address must survive the branch. *)

Lemma word_continuation f rc p n keep cs :
  word_layout f p rc -> frame_ready rc n -> poll_home rc p keep ->
  ready_poll rc (word_state rc p keep cs).
Proof.
  intros Layout Ready Saved. constructor.
  - split; [apply in_frame|]. intros delta Which.
    exact (header_skips_words _ _ _ _ _ _ _ Layout Ready Which).
  - exact (word_thread _ _ _ _ _ _ Layout Ready).
  - exact (word_after_call _ _ _ _ Saved).
Qed.

Lemma edge_knowledge md f p pl rc tm rm eb t :
  ready_blocks md f p pl rc tm rm ->
  In eb (allocated_blocks pl) -> In t (ejump_targets (eb_jump eb)) ->
  let bc := body_context_for md f p pl tm rm in
  let k := block_input rc p bc (edge_label t) in
  weaker (jump_input rc p bc eb) k = true /\
  (is_poll t = true -> ready_poll rc k).
Proof.
  intros Ready Here Edge bc k.
  pose proof (assigned_words _ _ _ _ _ _ _ (checked_body _ _ _ _ _ _ _ Ready)) as Assigned.
  pose proof (ready_layout _ _ _ _ _ _ Assigned) as Layout.
  pose proof (flow_rules _ _ _ _ _ _ Assigned _ Here) as Flow.
  pose proof (known_target _ _ _ _ _ _ _ Ready _ _ Here Edge) as Target.
  pose proof (supplies_live _ _ _ _ Flow (pointer_number tm p) t Edge Target) as Live.
  split.
  - apply (smaller_state f); [exact Layout| |].
    + intro Need. exact (proj1 (Live Need)).
    + intros c Hit. apply in_flat_map. exists t. now split.
  - intro Poll. apply (word_continuation _ _ _ _ _ _ Layout (ready_frame _ _ _ _ _ _ Assigned)).
    intros Keep h Place. apply (proj2 (Live Keep) Poll h).
    rewrite <- (link_register _ _ _ _ _ _ Assigned _ _ (address_number _ _ _ _ _ _ Assigned)).
    exact Place.
Qed.

Definition block_edges rc code table pl (dest : name -> knowledge) :=
  forall l, In l (map eb_label (allocated_blocks pl)) ->
    checked_edge weaker table (dest l) (label_pc code (block_label (rc_cx rc) l)) = true.

Definition next_requirement (dest : name -> knowledge) (next : option name) (out : option knowledge) :=
  forall l, next = Some l -> out = Some (dest l).

Theorem validated_jump md f p pl rc tm rm eb code table next out :
  ready_blocks md f p pl rc tm rm -> In eb (allocated_blocks pl) ->
  let bc := body_context_for md f p pl tm rm in
  let dest := block_input rc p bc in
  let pre := jump_input rc p bc eb in
  block_edges rc code table pl dest ->
  next_requirement dest next out ->
  let r := jump_route rc (eb_label eb) next (eb_jump eb) pre dest in
  graph_edges code table (route_labels r) ->
  checked_route (word_bounds_for pl rc) code (rc_cx rc) table pre r out.
Proof.
  intros Ready Here bc dest pre Branch Fall.
  pose proof (checked_body _ _ _ _ _ _ _ Ready) as Body.
  pose proof (assigned_words _ _ _ _ _ _ _ Body) as Assigned.
  apply (certified_jump _ _ _ _ _ _ _ _ _ _ _ (ordinary_frame _ _ _ _ _ _ _ Body)
    (standard_jump _ _ _ _ _ _ _ Ready _ Here)).
  - exact (keeps_frame _ _ _ _ _ (ready_layout _ _ _ _ _ _ Assigned)).
  - apply scratch_register; [reflexivity|now left].
  - intros t Edge. destruct (edge_knowledge _ _ _ _ _ _ _ _ _ Ready Here Edge) as [Input Poll].
    constructor; [exact Input|exact Poll| |].
    + apply Branch. exact (known_target _ _ _ _ _ _ _ Ready _ _ Here Edge).
    + unfold to_next. destruct next as [l|]; [|discriminate].
      intro Eq. apply term_eqb_eq in Eq. subst l. now apply Fall.
Qed.
