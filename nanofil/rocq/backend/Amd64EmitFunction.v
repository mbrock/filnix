(** We prove a rule for the complete allocated
    function. The emitter supplies rows for the
    prologue and each block's instructions. We
    combine these with the jump and exit proofs
    and check the table against the full listing,
    including the directives and data at its ends. *)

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
  Amd64Survives Amd64StaticUsesLines Amd64EmitBlock Amd64EmitSafety Amd64EmitBlocks Amd64BlockNames Amd64EmitNames
  Amd64EmitAgreement Amd64EmitListing EmitObject Amd64AuditInterface.
From Nanofil Require Walk.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


(** ## The public entry and the optional direct entry

    When all argument words arrive in registers, the
    direct entry needs no shim. The fast entry can
    therefore fall through a second label with the
    same incoming facts. *)

Definition empty_shim init :=
  let '(ls,_,_) := typed_locations (pl_incoming init) (pl_return init) in
  private_shim_acc (pl_incoming init) ls [] = [].

Definition entry_prefix rc init :=
  let impl := fast_name rc init in
  [Dir (DSection SText); p2align 4] ++ linkage_globl (pl_linkage init) impl ++
  [Dir (DType (LSym impl) (LSym "function"))].

Lemma prefix_fresh rc init name : skips_label name (entry_prefix rc init) = true.
Proof.
  unfold entry_prefix, linkage_globl. destruct (pl_linkage init) as [|s| |]; try reflexivity.
  destruct (String.eqb s "export"), (String.eqb s "weak"); reflexivity.
Qed.

Lemma entry_listing rc f pl rows :
  empty_shim (entry_plan f pl) ->
  allocated_head f pl rc = entry_prefix rc (entry_plan f pl) ++
    flat_map fragment_code (entry_nodes rc (entry_plan f pl) rows).
Proof.
  unfold allocated_head, entry_nodes, symbol_lines, entry_prefix, fast_name, empty_shim.
  set (init := entry_plan f pl).
  destruct (typed_locations _ _) as [[ls _] _]. intro Shim.
  destruct (has_private_entry init); rewrite ?Shim;
    cbn [flat_map node fragment_code frag_name frag_body frag_gap app];
    rewrite <- !app_assoc, !app_nil_r; reflexivity.
Qed.

Lemma entry_sequences a code table rc init rows post :
  sequence_ok a code (rc_cx rc) table starts (rentry_lines rc init) rows post ->
  sequence_chain a code (rc_cx rc) table (entry_nodes rc init rows) post.
Proof.
  intro Run. unfold entry_nodes. destruct (has_private_entry init).
  - apply start_node; [apply sequence_nil|now apply one_node].
  - now apply one_node.
Qed.

(** ## The complete listing

    After the last ordinary block the compiler emits
    an exceptional exit and its check handlers. The
    remaining lines can only be reached by a branch
    or a fallthrough. The graph proof rules out both
    routes into this suffix. *)

Definition trailing_lines rc pl init :=
  let cx := rc_cx rc in
  let bs := pl_blocks pl in
  let impl := fast_name rc init in
  not_function_block cx bs ++ runreachable_block rc bs ++ [Dir (DSize (LSym impl))] ++
  function_object_lines cx init impl ++ origins cx init (access_check_kinds bs) ++
  unreachable_message cx bs.

Lemma tail_listing rc f pl :
  pl_return (entry_plan f pl) = Plan.Registers ->
  allocated_tail f pl rc =
  flat_map fragment_code (exit_nodes rc (access_check_kinds (pl_blocks pl))) ++
    trailing_lines rc pl (entry_plan f pl).
Proof.
  intro Ret. unfold allocated_tail, trailing_lines, fast_name.
  rewrite Ret, exit_code. cbn [app]. now rewrite <- !app_assoc.
Qed.

Definition function_table rc gen pl init rows :=
  graph_table frag_rows (entry_prefix rc init) (function_nodes rc gen pl init rows)
    (trailing_lines rc pl init).

Record function_layout rc gen pl init : Prop := {
  label_origins : named_graph rc gen pl;
  direct_entry : empty_shim init;
  register_result : pl_return init = Plan.Registers;
  plain_edges : no_phis (rc_cx rc);
  matches_instructions : forall eb, In eb (allocated_blocks pl) -> body_matches rc gen eb;
  supported_exits : forall eb, In eb (allocated_blocks pl) -> simple_jump rc (eb_jump eb)
}.

Theorem function_listing rc gen f pl rows :
  let init := entry_plan f pl in
  function_layout rc gen pl init ->
  allocated_listing f pl rc =
    graph_code (entry_prefix rc init) (function_nodes rc gen pl init rows)
      (trailing_lines rc pl init).
Proof.
  intros init [_ Shim Ret Plain Bodies Exits]. unfold allocated_listing, graph_code, function_nodes.
  rewrite (entry_listing _ _ _ rows Shim), (tail_listing _ _ _ Ret), !flat_map_app,
    (block_listing _ _ _ Bodies Plain Exits). now rewrite <- !app_assoc.
Qed.


(** ## Closing the control flow proof

    The local proofs can assume edges to the labels
    in the graph. The layout theorem discharges this
    assumption using the actual generated rows. We
    do not need to discover a fixed point by running
    the assembly checker repeatedly. *)

Definition function_proofs a code rc gen pl init rows :=
  forall table,
    graph_edges code table (block_nodes rc gen (allocated_blocks pl)) ->
    graph_edges code table (exit_nodes rc (access_check_kinds (pl_blocks pl))) ->
    (exists eb rest, allocated_blocks pl = eb :: rest /\
      sequence_ok a code (rc_cx rc) table starts (rentry_lines rc init) rows
        (Some (starts_block gen (eb_label eb)))) /\
    (forall eb, In eb (allocated_blocks pl) -> block_proofs a code table rc gen eb).

Lemma run_function a code rc gen pl init rows :
  active_frame a rc (root_count init) ->
  function_proofs a code rc gen pl init rows ->
  runs_layout a code (rc_cx rc) (function_nodes rc gen pl init rows).
Proof.
  intros Active Proved table Links. unfold function_nodes in *.
  rewrite !graph_append in Links. destruct Links as [_ [BlockEdges ExitEdges]].
  destruct (Proved table BlockEdges ExitEdges) as [(eb & rest & First & Enter) Blocks].
  apply chain_append. split.
  - rewrite next_append, First, first_block_start. now apply entry_sequences.
  - apply chain_append. split.
    + now apply certified_blocks.
    + exact (exit_sequences _ _ _ _ _ _ _ Active).
Qed.

Lemma fast_name_is_symbol rc f pl :
  fast_name rc (entry_plan f pl) = symbol (from_plan pl (rc_cx rc)).
Proof. unfold entry_plan, share_param_lowers. destruct (shared_flights f); reflexivity. Qed.

Theorem function_checked a rc gen f pl rows :
  let init := entry_plan f pl in
  let code := allocated_listing f pl rc in
  function_layout rc gen pl init -> active_frame a rc (root_count init) ->
  function_proofs a code rc gen pl init rows ->
  arrival_table a code (symbol (from_plan pl (rc_cx rc))) (rc_cx rc)
    (function_table rc gen pl init rows) = true.
Proof.
  intros init code Layout Active Proofs. unfold function_table.
  eapply arrival_layout.
  - exact (function_listing _ _ _ _ rows Layout).
  - destruct (fast_entry rc init rows) as (f0 & Here & Name & Start).
    exists f0. split; [apply in_or_app; now left|].
    split; [rewrite Name; apply fast_name_is_symbol|exact Start].
  - intros. apply prefix_fresh.
  - exact (agrees_in_function _ _ _ _ _ (label_origins _ _ _ _ Layout)).
  - exact (run_function _ _ _ _ _ _ _ Active Proofs).
Qed.
