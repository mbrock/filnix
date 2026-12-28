(** We prove that the allocated emitter supplies
    a certificate for every supported control flow
    graph. A check adds permissions. The IR validator
    tells us which permissions cross an edge, and
    the register validator tells us where to find
    each live pointer. The theorem covers any map
    that passes register validation. *)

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
  Amd64EmitEdges Amd64EmitLiveness Amd64EmitAllocation Amd64Survives Amd64AuditInterface
  Amd64WordSubset Amd64WordEvidence Amd64WordSelection Amd64WordContract Amd64WordState
  Amd64WordBudget Amd64WordBody Amd64WordIncoming Amd64StaticUsesLines Amd64AllocatedCollision
  Amd64WordControl Amd64EmitInline Amd64EmitBlock Amd64EmitBlocks Amd64EmitAgreement Amd64EmitListing
  Amd64EmitFunction Amd64AuditSafety.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


(** ## Generating the table

    The producer reads the IR facts and the live sets
    for this allocation. It uses those facts at every
    block boundary, including the targets of backedges.
    It has no search budget and never runs the checker
    to decide what to emit. *)

Definition word_producer rc p bc :=
  BlockProducer (block_input rc p bc) (jump_input rc p bc) (instruction_parts rc p bc).

Definition emitted_rows md f p pl rc tm rm :=
  let init := entry_plan f pl in
  let gen := word_producer rc p (body_context_for md f p pl tm rm) in
  function_table rc gen pl init (entry_rows rc p f init).

Lemma word_body_layout md f p pl rc tm rm bc eb :
  ready_body md f p pl rc tm rm -> In eb (allocated_blocks pl) ->
  let gen := word_producer rc p bc in
  body_matches rc gen eb /\ indexed_by (Z.le 0) (produce_insts gen eb).
Proof.
  intros Ready Member gen.
  destruct (paired_source _ _ _ _ (chosen_blocks _ _ _ _ _ _ _ Ready) Member)
    as (b & _ & _ & _ & _ & ins & Body & _ & Rules).
  destruct (Rules RCX RDX) as (out & _ & List).
  unfold gen, body_matches, block_instructions, word_producer.
  cbn [produce_insts]. unfold instruction_parts. rewrite Body.
  exact (body_listing _ _ _ _ _ _ _ _ _ _ List).
Qed.

Lemma word_function_layout md f p pl rc tm rm :
  ready_blocks md f p pl rc tm rm ->
  let gen := word_producer rc p (body_context_for md f p pl tm rm) in
  function_layout rc gen pl (entry_plan f pl).
Proof.
  intros Ready gen.
  pose proof (word_body_layout md f p pl rc tm rm (body_context_for md f p pl tm rm))
    as Bodies.
  pose proof (checked_body _ _ _ _ _ _ _ Ready) as Body.
  pose proof (entry_convention _ _ _ _ _ _ _ Ready) as Form.
  pose proof (assigned_words _ _ _ _ _ _ _ (checked_body _ _ _ _ _ _ _ Ready)) as Assigned.
  pose proof (standard_jump _ _ _ _ _ _ _ Ready) as Exits.
  constructor.
  - constructor.
    + exact (table_blocks _ _ _ _ _ _ Assigned).
    + exact (plan_labels _ _ _ _ _ _ _ Ready).
    + exact (unique_labels _ _ _ _ _ _ _ Ready).
    + intros eb Member. exact (proj2 (Bodies eb Body Member)).
    + intros s Member. exact (describe_label _ _ _ _ Exits Member).
  - exact (word_shim rc _ _ _ Form).
  - exact (proj1 (proj2 Form)).
  - exact (empty_edges _ _ _ _ _ _ _ Ready).
  - intros eb Member. exact (proj1 (Bodies eb Body Member)).
  - exact Exits.
Qed.

Lemma linked_handlers rc code table pl :
  graph_edges code table (exit_nodes rc (access_check_kinds (pl_blocks pl))) ->
  all_handlers code table rc pl.
Proof.
  intros Links kind Member. apply (Links (failure_node rc kind)). right. now apply in_map.
Qed.

Theorem word_function_proofs md f p pl rc tm rm code :
  ready_blocks md f p pl rc tm rm ->
  let init := entry_plan f pl in
  let gen := word_producer rc p (body_context_for md f p pl tm rm) in
  function_proofs (word_bounds_for pl rc) code rc gen pl init (entry_rows rc p f init).
Proof.
  intros Ready init gen table BlockLinks ExitLinks.
  pose proof (checked_body _ _ _ _ _ _ _ Ready) as Body.
  pose proof (assigned_words _ _ _ _ _ _ _ Body) as Assigned.
  pose proof (ready_layout _ _ _ _ _ _ Assigned) as Layout.
  pose proof (ordinary_frame _ _ _ _ _ _ _ Body) as Active.
  split.
  - destruct (initial_block _ _ _ _ _ _ _ Ready) as (eb & rest & First & Empty).
    exists eb,rest. split; [exact First|].
    assert (Placed : placed_words (word_bounds_for pl rc) rc (root_count init) f p)
      by now split.
    eapply sequence_weaken.
    + exact (word_prologue _ _ _ _ _ _ _ (entry_convention _ _ _ _ _ _ _ Ready) Placed).
    + apply (smaller_state f); [exact Layout|reflexivity|]. now rewrite Empty.
  - intros eb Member. split.
    + exact (all_bodies _ _ _ _ _ _ _ _ _ Body (linked_handlers _ _ _ _ ExitLinks) eb Member).
    + intros next out Fall.
      exact (validated_jump _ _ _ _ _ _ _ _ _ _ next out Ready Member
        (block_target _ _ _ _ _ BlockLinks) Fall).
Qed.


(** ## Checking every accepted assignment

    The register map and the frame policy are
    arbitrary here. The premises mention the source
    program, a successful lowering and the register
    validator. The conclusion computes both the real
    listing and the table that explains it. *)

Theorem accepted_map_checked md f p sy pl tm cm ns count rm framed :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  fits_budget f -> lower_function sy f = Some pl -> numbering f = (tm,cm,ns,count) ->
  valid_alloc cm (parameters f tm) (numbered_blocks pl tm) rm = true ->
  let rc := assigned_context sy f pl (rev' ns) cm rm framed in
  let spec := from_plan pl (rc_cx rc) in
  arrival_table (bounds spec) (allocated_listing f pl rc) (symbol spec) (context spec)
    (emitted_rows md f p pl rc tm rm) = true.
Proof.
  intros Valid Fn Sub Fits Lower Numbers Alloc rc spec.
  pose proof (validated_blocks_ready _ _ _ _ _ _ _ _ _ _ framed
    Valid Fn Sub Fits Lower Numbers Alloc) as Ready.
  unfold emitted_rows.
  exact (function_checked _ _ _ _ _ _
    (word_function_layout _ _ _ _ _ _ _ Ready)
    (ordinary_frame _ _ _ _ _ _ _ (checked_body _ _ _ _ _ _ _ Ready))
    (word_function_proofs _ _ _ _ _ _ _ _ Ready)).
Qed.


(** ## Safety at the parameter interface

    The incoming lower bounds depend on the plan
    and calling convention. We can identify the
    argument that authorizes each attempted payload
    access even for a register map different from
    the one the allocator would have chosen. *)

Lemma plan_permissions sy f pl cx code :
  lower_function sy f = Some pl ->
  let spec := from_plan pl cx in
  procedure_abi (bounds spec) code (symbol spec) ->
  safe_entry sy f spec code.
Proof.
  intros Lower spec Checked w rt hs Layout Poll tick pc v Seen.
  destruct (Checked w rt hs Layout Poll tick pc v Seen) as [Intact Instructions].
  split; [exact Intact|]. intros name suffix args At.
  destruct (Instructions _ _ _ At)
    as [(op & stack & Decoded & _ & Before & After) Return].
  exists op. split; [exact Decoded|]. split.
  - intros addr width need Touch p.
    destruct (Before _ _ _ Touch) as (Allowed & _ & _ & _ & Permission & _).
    split; [exact Allowed|]. intro Payload.
    destruct (Permission Payload) as (r & obj & Root & Access).
    exists r,obj. split; [|exact (conj Root Access)].
    destruct (lower_parameter _ _ _ _ Lower Root) as (d & short & Param & Input & Reg).
    rewrite (lowered_words _ _ _ Lower) in Input.
    exists d, short, pl. exact (conj Lower (conj Param (conj Input Reg))).
  - intros act t Step. destruct (After _ _ Step) as (Effect & Kept & _).
    split; [exact Effect|]. split; [exact Kept|].
    intros target ->. exact (Return target t Step).
Qed.

Theorem accepted_map_safe md f p sy pl tm cm ns count rm framed :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  fits_budget f -> lower_function sy f = Some pl -> numbering f = (tm,cm,ns,count) ->
  valid_alloc cm (parameters f tm) (numbered_blocks pl tm) rm = true ->
  let rc := assigned_context sy f pl (rev' ns) cm rm framed in
  safe_entry sy f (from_plan pl (rc_cx rc)) (allocated_listing f pl rc).
Proof.
  intros Valid Fn Sub Fits Lower Numbers Alloc rc.
  apply (plan_permissions _ _ _ _ _ Lower).
  exact (arrival_table_sound _ _ _ _ _
    (accepted_map_checked _ _ _ _ _ _ _ _ _ _ framed Valid Fn Sub Fits Lower Numbers Alloc)).
Qed.
