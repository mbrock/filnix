(** We prove memory safety for the ordinary register
    emitter on a fragment of validated IR. The source
    restriction describes instructions in each block.
    It does not specify the graph, block order, register
    assignment or emitted lines. For every successful
    compilation we produce a table and prove the
    checker accepts it. *)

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
  Amd64WordControl Amd64EmitBlock Amd64EmitBlocks Amd64EmitAgreement Amd64EmitListing
  Amd64EmitFunction Amd64AuditSafety Amd64WordEmitter.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


(** ## Explaining the allocator's choice

    The emitter records the selected homes but does
    not return the map of temporary numbers. We run
    its allocation step to recover that map for the
    producer. The proof uses the validation guarantee
    of the step and leaves its algorithm opaque. *)

Definition choose_registers f pl tm cm :=
  allocate_regs cm (nm_find FrameSlots.va_snapshot tm)
    (parameters f tm) (numbered_blocks pl tm).

Definition certify md f pl rc :=
  let '(tm,cm,_,_) := numbering f in
  match fn_params f, choose_registers f pl tm cm with
  | (P,p) :: _, Some rm => Some (emitted_rows md f p pl rc tm rm)
  | _, _ => None
  end.

Lemma certificate_produced md f p pl rc tm cm ns count rm :
  word_parameters p (fn_params f) ->
  numbering f = (tm,cm,ns,count) -> choose_registers f pl tm cm = Some rm ->
  certify md f pl rc = Some (emitted_rows md f p pl rc tm rm).
Proof.
  intros Params Numbers Chosen. unfold certify. rewrite Numbers, Chosen.
  now destruct Params as (tail & -> & _).
Qed.

Lemma chosen_registers sy f pl rc :
  context_selection sy f pl rc ->
  exists tm cm ns count rm, numbering f = (tm,cm,ns,count) /\
    choose_registers f pl tm cm = Some rm /\
    valid_alloc cm (parameters f tm) (numbered_blocks pl tm) rm = true /\
    rc = assigned_context sy f pl (rev' ns) cm rm (rc_framed rc).
Proof.
  unfold context_selection. fold (numbering f). destruct (numbering f) as [[[tm cm] ns] count].
  intros (rm & Chosen & Same). exists tm,cm,ns,count,rm.
  split; [reflexivity|]. split; [exact Chosen|]. split; [|exact Same].
  now apply allocate_regs_valid in Chosen.
Qed.

Definition supported_native f := fits_budget f /\ exists p, supported_function p f.

Definition native_functions (md : Syntax.module) :=
  forall f, In (IFunc f) md -> supported_native f.

Theorem register_emission_checked md f sy pl code :
  valid md = Some true -> In (IFunc f) md -> supported_native f ->
  lower_function sy f = Some pl -> function_code_allocated sy f pl = Some code ->
  exists rc spec rows,
    allocated_context sy f pl = Some rc /\
    function_interface sy f = Some spec /\
    certify md f pl rc = Some rows /\
    arrival_table (bounds spec) code (symbol spec) (context spec) rows = true.
Proof.
  intros Valid Fn [Fits [p Sub]] Lower Emit.
  destruct (allocated_body_at _ _ _ _ Emit) as (rc & tail & Built & Choice & _).
  rewrite allocation_listing, Built in Emit. injection Emit as <-.
  destruct (chosen_registers _ _ _ _ Choice)
    as (tm & cm & ns & count & rm & Numbers & Chosen & Alloc & Same).
  exists rc,(from_plan pl (rc_cx rc)),(emitted_rows md f p pl rc tm rm).
  split; [exact Built|]. split.
  - unfold function_interface, selected_emitter. rewrite Lower, (proj1 (supported_convention _ _ Sub)),
      (proj1 (word_plan _ _ _ _ _ Valid Fn Sub Lower)), Built. reflexivity.
  - split.
    + exact (certificate_produced _ _ _ _ _ _ _ _ _ _ (proj1 Sub) Numbers Chosen).
    + rewrite Same. exact (accepted_map_checked _ _ _ _ _ _ _ _ _ _ (rc_framed rc)
        Valid Fn Sub Fits Lower Numbers Alloc).
Qed.


(** ## The ordinary compiler entry

    A source function can occur alongside unrelated
    functions and data. For an individual function
    we require support only for that function. The
    compiler can decline to lower a function or fail
    to find a register assignment. The theorem covers
    every listing it returns. *)

Theorem ordinary_checked md f sy code :
  valid md = Some true -> In (IFunc f) md -> supported_native f ->
  item_code_allocated sy (IFunc f) = Some code ->
  exists pl rc spec rows,
    lower_function sy f = Some pl /\
    allocated_context sy f pl = Some rc /\
    function_code_allocated sy f pl = Some code /\
    function_interface sy f = Some spec /\
    certify md f pl rc = Some rows /\
    arrival_table (bounds spec) code (symbol spec) (context spec) rows = true.
Proof.
  intros Valid Fn Shape. destruct Shape as [Fits [p Sub]].
  cbn [item_code_allocated]. destruct (lower_function sy f) as [pl|] eqn:Lower; [|discriminate].
  rewrite (proj1 (supported_convention _ _ Sub)). intro Emit.
  destruct (register_emission_checked md f sy pl code Valid Fn
    (conj Fits (ex_intro _ p Sub)) Lower Emit) as (rc & spec & rows & Built & Spec & Produced & Pass).
  exists pl,rc,spec,rows. split; [reflexivity|]. split; [exact Built|]. split; [exact Emit|].
  exact (conj Spec (conj Produced Pass)).
Qed.

Theorem ordinary_safe md f sy code :
  valid md = Some true -> In (IFunc f) md -> supported_native f ->
  item_code_allocated sy (IFunc f) = Some code ->
  exists spec, function_interface sy f = Some spec /\ safe_entry sy f spec code.
Proof.
  intros Valid Fn Sub Emit.
  destruct (ordinary_checked _ _ _ _ Valid Fn Sub Emit)
    as (pl & rc & spec & rows & _ & _ & _ & Spec & _ & Pass).
  exists spec. split; [exact Spec|].
  exact (entry_permissions _ _ _ _ Spec (arrival_table_sound _ _ _ _ _ Pass)).
Qed.

Corollary validated_native md :
  valid md = Some true -> native_functions md ->
  forall f, In (IFunc f) md ->
  let sy := module_symbols md in
  forall code, item_code_allocated sy (IFunc f) = Some code ->
  exists spec, function_interface sy f = Some spec /\ safe_entry sy f spec code.
Proof.
  intros Valid Family f Fn sy code Emit.
  exact (ordinary_safe _ _ _ _ Valid Fn (Family _ Fn) Emit).
Qed.
