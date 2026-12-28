(** The proof divides the listing at the labels
    that can receive jumps. A trip can reach its
    own header again through the last fragment
    of the backedge. The two remaining fragments
    handle return and failure. *)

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
  Amd64EmitBranch Amd64CopyBackedge Amd64MovesSupport Amd64CopyGuard.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.


Definition copy_open :=
  Fragment copy_entry starts copy_prologue copy_header_rows [].

Definition trip_fragment n ms rows :=
  Fragment copy_loop_target copy_start (trip_lines n ms) (trip_rows n rows) [].

Definition again_fragment :=
  Fragment copy_poll_target copy_start copy_again [Some copy_start] [].

Definition exit_fragment :=
  Fragment copy_exit_target copy_start copy_exit copy_exit_rows copy_exception.

Definition fail_fragment n :=
  Fragment (copy_failure n) copy_ready (copy_report_lines n) (copy_report_rows n) [ins0 "ud2" []].

Definition copy_fragments n ms rows :=
  [copy_open;trip_fragment n ms rows;again_fragment;exit_fragment;fail_fragment n].

Definition copy_cells n ms := copy_steps n copy_nonzero ms.

Definition copy_graph n ms := copy_fragments n ms (copy_cells n ms).

Lemma copy_header_parts :
  copy_header ++ [label (block_label copy_cx (TAtom "entry"))] =
    copy_prefix ++ label copy_entry :: copy_prologue.
Proof. vm_compute. reflexivity. Qed.

Lemma graph_next f fs rest :
  flat_map fragment_code (f :: fs) ++ rest =
  label (frag_name f) :: frag_body f ++ frag_gap f ++ (flat_map fragment_code fs ++ rest).
Proof.
  cbn [flat_map fragment_code app]. now rewrite <- !app_assoc.
Qed.

Lemma header_prefix suffix :
  copy_header ++ label (block_label copy_cx (TAtom "entry")) :: suffix =
    copy_prefix ++ label copy_entry :: copy_prologue ++ suffix.
Proof.
  pose proof (f_equal (fun xs => xs ++ suffix) copy_header_parts) as E.
  cbn beta in E. rewrite <- !app_assoc in E. exact E.
Qed.

Lemma copy_fragment_lines n ms rows :
  graph_code copy_prefix (copy_fragments n ms rows) (copy_info n) = copy_listing n ms.
Proof.
  unfold graph_code, copy_fragments, copy_listing, copy_body.
  rewrite !graph_next.
  cbn [flat_map copy_open trip_fragment again_fragment exit_fragment
    fail_fragment frag_name frag_body frag_gap app].
  rewrite copy_back_parts, copy_handler_parts, header_prefix.
  assert (Loop : block_label copy_cx (TAtom "loop") = copy_loop_target)
    by (vm_compute; reflexivity).
  assert (Exit : block_label copy_cx (TAtom "exit") = copy_exit_target)
    by (vm_compute; reflexivity).
  rewrite Loop, Exit.
  unfold trip_lines, copy_guard.
  generalize copy_prologue copy_setup (access_check copy_cx (patch_kind n))
    (flat_map copy_lines ms) copy_turn copy_again copy_exit copy_exception
    (copy_report_lines n) (copy_info n).
  intros. rewrite <- !app_assoc.
  cbn [app]. now rewrite <- app_assoc.
Qed.

(** ## The labels

    No word move contains a label. The extra labels
    in the prologue and the exception path have
    distinct names from the branch targets. *)

Lemma copy_skips target n ms :
  skips_label target (trip_lines n ms) = true.
Proof.
  assert (Clear : skips_label target (flat_map copy_lines ms) = true).
  { induction ms as [|[[] z] ms IH]; [reflexivity|exact IH|exact IH]. }
  unfold trip_lines. rewrite !skips_app, Clear. reflexivity.
Qed.

Lemma other_name f target :
  String.eqb (frag_name f) (frag_name target) = false ->
  frag_name f = frag_name target -> frag_start f = frag_start target.
Proof. intros No Eq. rewrite Eq, String.eqb_refl in No. discriminate. Qed.

Lemma copy_unshadowed n ms rows :
  unshadowed copy_prefix (copy_fragments n ms rows).
Proof.
  intros target Member. split; [reflexivity|].
  intros f Found. split.
  - destruct Member as [<-|[<-|[<-|[<-|[<-|[]]]]]];
      destruct Found as [<-|[<-|[<-|[<-|[<-|[]]]]]];
      first [intro;reflexivity|apply other_name;reflexivity].
  - destruct Found as [<-|[<-|[<-|[<-|[<-|[]]]]]].
    + destruct Member as [<-|[<-|[<-|[<-|[<-|[]]]]]]; reflexivity.
    + cbn [trip_fragment frag_body frag_gap]. rewrite app_nil_r. apply copy_skips.
    + reflexivity.
    + destruct Member as [<-|[<-|[<-|[<-|[<-|[]]]]]]; reflexivity.
    + reflexivity.
Qed.


Lemma has_line (xs : list line) :
  match xs with [] => false | _ :: _ => true end = true -> xs <> [].
Proof. intros Present ->. discriminate. Qed.

Lemma copy_opens n ms rows f :
  In f (copy_fragments n ms rows) -> opens_fragment f.
Proof.
  intros [<-|[<-|[<-|[<-|[<-|[]]]]]].
  all: split; [apply has_line;reflexivity|reflexivity].
Qed.

(** ## Connecting the paths

    The prologue and the body both have a fallthrough.
    The jump on the backedge, the return and the
    reporter close their paths. The graph supplies
    the target facts to each local proof. *)

Theorem copy_paths n s d ms code :
  valid (loop_module n s d ms) = Some true -> (n <= 2147483647)%Z ->
  let fs := copy_graph n (moves s d ms) in
  proves_layout copy_bounds code copy_cx fs fs.
Proof.
  intros Valid Size fs. split.
  - intros table Links pc At. apply enter_copy.
  - split.
    + intros table Links pc At. destruct At as [_ At].
      apply placed_append in At as [Body _].
      eapply checked_trip; [exact Valid|exact Size|exact Body| | |].
      * apply (Links (fail_fragment n)). right; right; right; right; now left.
      * apply (Links exit_fragment). right; right; right; now left.
      * apply (Links again_fragment). right; right; now left.
    + split.
      * apply closed_fragment. intros table Links pc At. apply segment_jump.
        apply (Links (trip_fragment n (moves s d ms) (copy_cells n (moves s d ms)))).
        right; now left.
      * split.
        -- intros table Links pc At. apply leave_copy.
        -- split; [|exact I]. intros table Links pc At. apply report_copy.
Qed.

Theorem loop_table_checked n s d ms :
  valid (loop_module n s d ms) = Some true -> (n <= 2147483647)%Z ->
  let fs := copy_graph n (moves s d ms) in
  abi_table copy_bounds (copy_listing n (moves s d ms)) copy_entry copy_cx
    (graph_table frag_rows copy_prefix fs (copy_info n)) = true.
Proof.
  intros Valid Size fs. apply layout_checked.
  - symmetry. exact (copy_fragment_lines n (moves s d ms) (copy_cells n (moves s d ms))).
  - exists copy_open. split; [now left|now split].
  - exact (copy_unshadowed n (moves s d ms) (copy_cells n (moves s d ms))).
  - exact (copy_opens n (moves s d ms) (copy_cells n (moves s d ms))).
  - exact (copy_paths _ _ _ _ _ Valid Size).
Qed.
