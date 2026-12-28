(** We assemble the paths of a relay into one
    certificate. A backedge can reach the same
    entry facts as the prologue. A failure at
    either guard reaches the reporter for that
    particular access. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain Amd64EmitPair Amd64EmitLinks Amd64EmitGraph Amd64EmitJump
  Amd64Checks Amd64Guarded Amd64LoopGuard Amd64AuditGuard Amd64AuditFindGuard
  Amd64AuditOperand Amd64EmitSpan Amd64EmitBounds
  Amd64EmitEnd Amd64Patch Amd64PatchBody Amd64PatchCode Amd64ByteFamily Amd64PatchEntry
  Amd64EmitLiteral Amd64PatchStore Amd64EmitWords Amd64EmitWordStep Amd64EmitWordRun
  Amd64WordMoves Amd64MovesFuse Amd64MovesPlan Amd64MovesBlocks Amd64MovesCode
  Amd64CopyLoop Amd64CopyEvidence Amd64CopyBody Amd64CopyCode Amd64CopyEntry
  Amd64EmitBranch Amd64CopyBackedge Amd64Overlay Amd64TwinWords
  Amd64Relay Amd64RelayFuse Amd64RelayLayout Amd64RelayBody Amd64RelayCode Amd64RelayEntry
  Amd64AuditWriteAccess Amd64EmitHalf Amd64EmitGuardWord Amd64TwinValid Amd64TwinBody Amd64RelayEvidence
  Amd64RelayBlocks Amd64RelayGuard Amd64RelayStores Amd64EmitTargets Amd64CopyGraph.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.


Definition relay_open inline :=
  Fragment copy_entry starts (relay_prologue inline) (relay_header_rows inline) [].

Definition relay_trip_fragment inline d side ws cells :=
  Fragment copy_loop_target (relay_start inline) (relay_trip_lines inline d side ws)
    ((relay_first_rows inline ++ relay_second_rows inline d side) ++ cells ++ relay_turn_rows inline)
    [].

Definition relay_again inline :=
  Fragment copy_poll_target (relay_start inline) copy_again [Some (relay_start inline)] [].

Definition relay_close inline :=
  Fragment copy_exit_target (relay_start inline) (relay_exit inline) (relay_exit_rows inline)
    (relay_exception inline).

Definition relay_fail inline k :=
  Fragment (relay_failure inline k) (relay_start inline)
    (relay_report_lines inline k) (relay_report_rows inline k) [ins0 "ud2" []].

Definition relay_fragments inline d side ws cells :=
  [relay_open inline;relay_trip_fragment inline d side ws cells;
   relay_again inline;relay_close inline;
   relay_fail inline read_kind;relay_fail inline (patch_kind 8)].

Definition relay_graph inline d side ws :=
  relay_fragments inline d side ws (extra_rows d ws).

Lemma relay_header_parts inline tail :
  relay_header inline ++ label (block_label (relay_cx inline) (TAtom "entry")) :: tail =
    relay_prefix_lines inline ++ label copy_entry :: relay_prologue inline ++ tail.
Proof. destruct inline; vm_compute; reflexivity. Qed.

Lemma relay_fragment_lines inline d side ws cells :
  graph_code (relay_prefix_lines inline) (relay_fragments inline d side ws cells)
    (relay_info inline) = relay_listing inline d side ws.
Proof.
  unfold graph_code, relay_fragments, relay_listing, relay_body_lines.
  rewrite !graph_next.
  cbn [flat_map relay_open relay_trip_fragment relay_again relay_close relay_fail
       frag_name frag_body frag_gap app].
  rewrite relay_back_parts, !relay_handler_parts, relay_header_parts.
  assert (Loop : block_label (relay_cx inline) (TAtom "loop") = copy_loop_target)
    by (destruct inline; vm_compute; reflexivity).
  assert (Exit : block_label (relay_cx inline) (TAtom "exit") = copy_exit_target)
    by (destruct inline; vm_compute; reflexivity).
  rewrite Loop, Exit. unfold relay_trip_lines.
  generalize (relay_prologue inline) (relay_first inline) (relay_second inline d side)
    (flat_map relay_lines ws) (relay_turn inline) copy_again (relay_exit inline)
    (relay_exception inline) (relay_report_lines inline read_kind)
    (relay_report_lines inline (patch_kind 8)) (relay_info inline).
  intros. rewrite <- !app_assoc. cbn [app]. now rewrite <- !app_assoc.
Qed.


(** ## Validating the labels

    No instruction in a trip defines a label.
    The extra labels in the prologue and the
    exception path are distinct from the names
    of all six entries. *)

Lemma relay_skips target inline d side ws :
  skips_label target (relay_trip_lines inline d side ws) = true.
Proof.
  assert (Clear : skips_label target (flat_map relay_lines ws) = true).
  { induction ws as [|[] ws IH]; [reflexivity|exact IH|exact IH]. }
  unfold relay_trip_lines. rewrite !skips_app, Clear.
  unfold relay_second, relay_next, relay_sum.
  destruct inline, side as [[]|]; destruct (d =? 0)%Z; vm_compute; reflexivity.
Qed.

Lemma relay_unshadowed inline d side ws cells :
  unshadowed (relay_prefix_lines inline) (relay_fragments inline d side ws cells).
Proof.
  apply unique_entries.
  - destruct inline; vm_compute; reflexivity.
  - destruct inline; vm_compute; reflexivity.
  - intros f [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
    2: cbn [relay_trip_fragment frag_body frag_gap]; rewrite app_nil_r;
      unfold skips_entries; apply forallb_forall; intros; apply relay_skips.
    all: destruct inline; vm_compute; reflexivity.
Qed.

Lemma relay_opens inline d side ws cells f :
  In f (relay_fragments inline d side ws cells) -> opens_fragment f.
Proof.
  intros [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
  all: split; [apply has_line;destruct inline; reflexivity|destruct inline;reflexivity].
Qed.


(** ## Closing the loop

    The branch proofs ask for the target facts
    that the graph advertises. We check the path
    starting at each label and then discharge the
    requests against the completed table. *)

Theorem relay_paths d ws code :
  valid (relay_module d ws) = Some true -> relay_shape d ws ->
  let inline := relay_inline d ws in
  let side := relay_side d in
  let fs := relay_graph inline d side ws in
  proves_layout relay_bounds code (relay_cx inline) fs fs.
Proof.
  intros Valid Shape inline side fs. split.
  - intros table Links pc At. apply enter_relay.
  - split.
    + intros table Links pc At. apply (certified_trip d ws _ _ _ Valid Shape).
      * apply (Links (relay_fail inline read_kind)). right; right; right; right; now left.
      * apply (Links (relay_fail inline (patch_kind 8))). right; right; right; right; right; now left.
      * apply (Links (relay_close inline)). right; right; right; now left.
      * apply (Links (relay_again inline)). right; right; now left.
    + split.
      * apply closed_fragment. intros table Links pc At. apply segment_jump.
        apply (Links (relay_trip_fragment inline d side ws (extra_rows d ws))).
        right; now left.
      * split.
        -- intros table Links pc At. apply leave_relay.
        -- split.
           ++ intros table Links pc At. apply report_relay.
           ++ split; [|exact I]. intros table Links pc At. apply report_relay.
Qed.

Theorem relay_table_checked d ws :
  valid (relay_module d ws) = Some true -> relay_shape d ws ->
  let inline := relay_inline d ws in
  let side := relay_side d in
  let fs := relay_graph inline d side ws in
  abi_table relay_bounds (relay_listing inline d side ws) copy_entry (relay_cx inline)
    (graph_table frag_rows (relay_prefix_lines inline) fs (relay_info inline)) = true.
Proof.
  intros Valid Shape inline side fs. apply layout_checked.
  - symmetry. exact (relay_fragment_lines inline d side ws (extra_rows d ws)).
  - exists (relay_open inline). split; [now left|now split].
  - exact (relay_unshadowed inline d side ws (extra_rows d ws)).
  - exact (relay_opens inline d side ws (extra_rows d ws)).
  - exact (relay_paths _ _ _ Valid Shape).
Qed.
