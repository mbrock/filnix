(** A function can branch to different handlers for
    checks of different widths. The entry facts for
    every handler describe the same frame and thread
    word. The reporter also needs the right origin
    label for its check. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain
  Amd64Checks Amd64Guarded Amd64LoopGuard Amd64AuditGuard Amd64AuditFindGuard
  Amd64AuditOperand Amd64EmitSpan Amd64EmitBounds
  Amd64EmitEnd Amd64Patch Amd64PatchBody Amd64PatchCode Amd64ByteFamily Amd64PatchEntry Amd64EmitLiteral Amd64PatchStore
  Amd64EmitPair Amd64PatchPath Amd64EmitBuffer Amd64OverlayCode Amd64OverlayTable Amd64EmitHalf
  Amd64Overlay Amd64TwinWords Amd64TwinValid Amd64TwinLayout Amd64TwinBody Amd64TwinCode
  Amd64TwinEntry Amd64TwinDistance Amd64EmitGuardStore Amd64AllocatedHome
  Amd64TwinStores Amd64TwinTable Amd64EmitLinks Amd64EmitGraph
  Amd64WriteChecks Amd64WriteLayout Amd64WriteBody Amd64WriteKinds Amd64WriteCode.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.


Definition reporter_args form location :=
  rpanic_link (twin_rc empty_symbols false form) ++
  [ins "mov" "q" [reg "rax"; reg "rdi"];
   ins "mov" "q" [reg "rcx"; reg "rsi"];
   ins "lea" "q" [rip location; reg "rdx"]].

Definition write_report form k :=
  reporter_args form (check_origin_label (cx_name patch_cx) k).

Definition report_fragment form k :=
  let report := write_report form k in
  Fragment (check_fail_label patch_cx k) (on_failure form)
    (report ++ [report_call]) (closing_rows (twin_bounds form) (on_failure form) report)
    [ins0 "ud2" []].

Lemma report_code form k : fragment_code (report_fragment form k) = write_handler form k.
Proof.
  unfold fragment_code, report_fragment, write_report, reporter_args, write_handler,
    rcheck_fail_block, check_fail_label.
  cbn [frag_name frag_body frag_gap twin_rc rc_cx].
  assert (Name : cx_name (twin_cx form) = cx_name patch_cx) by now destruct form as [| |[]].
  rewrite Name, <- !app_assoc. reflexivity.
Qed.

Lemma report_open form k : opens_fragment (report_fragment form k).
Proof.
  unfold opens_fragment. cbn [report_fragment frag_body frag_rows]. unfold write_report.
  generalize (check_origin_label (cx_name patch_cx) k). intro loc.
  destruct form as [| |[]]; vm_compute; split.
  all: first [discriminate|reflexivity].
Qed.

Lemma report_skips target form k :
  let f := report_fragment form k in
  skips_label target (frag_body f ++ frag_gap f) = true.
Proof.
  cbn [report_fragment frag_body frag_gap]. unfold write_report.
  generalize (check_origin_label (cx_name patch_cx) k). intro loc.
  destruct form as [| |[]]; reflexivity.
Qed.

Lemma report_proved form k code fs :
  proves_fragment (twin_bounds form) code patch_cx fs (report_fragment form k).
Proof.
  intros table _ pc _. cbn [report_fragment frag_start frag_body frag_rows].
  apply closing_segment. unfold write_report.
  generalize (check_origin_label (cx_name patch_cx) k). intro loc.
  destruct form as [| |[]]; vm_compute; reflexivity.
Qed.


(** ## Combining the handlers with the body

    The function starts at its public symbol. It
    places the exception exit after the normal return
    and then emits the handlers in the order of the
    check kinds. We leave the exception exit empty
    because this body has no edge to it. *)

Definition write_prefix := firstn 4 patch_prefix.

Definition main_fragment body rows := Fragment patch_entry starts body rows patch_exception.

Definition with_reports form body rows ks :=
  main_fragment body rows :: map (report_fragment form) ks.

Definition report_table form body rows ks :=
  graph_table frag_rows write_prefix (with_reports form body rows ks) (write_data form ks).

Lemma report_blocks form ks :
  flat_map fragment_code (map (report_fragment form) ks) = flat_map (write_handler form) ks.
Proof.
  induction ks; [reflexivity|]. cbn [map flat_map]. now rewrite report_code, IHks.
Qed.

Lemma reported_function form body rows ks :
  graph_code write_prefix (with_reports form body rows ks) (write_data form ks) =
    patch_prefix ++ body ++ writes_after form ks.
Proof.
  unfold graph_code, with_reports, writes_after.
  cbn [flat_map]. rewrite report_blocks.
  cbn [fragment_code main_fragment frag_name frag_body frag_gap app].
  rewrite <- !app_assoc. reflexivity.
Qed.

Definition body_names body ks :=
  skips_label patch_entry body = true /\
  forall k, In k ks -> skips_label (check_fail_label patch_cx k) body = true.

Lemma report_names form body rows ks :
  body_names body ks ->
  unshadowed write_prefix (with_reports form body rows ks).
Proof.
  intros [Entry Others] target [<-|Found].
  - split; [reflexivity|]. intros f [<-|Member].
    + split; [reflexivity|].
      cbn [main_fragment frag_body frag_gap frag_name]. now rewrite skips_app, Entry.
    + apply in_map_iff in Member as (k & <- & _).
      split; [discriminate|apply report_skips].
  - apply in_map_iff in Found as (k & <- & Inside).
    split; [reflexivity|]. intros f [<-|Member].
    + split; [discriminate|].
      cbn [main_fragment report_fragment frag_body frag_gap frag_name].
      rewrite skips_app, (Others _ Inside). reflexivity.
    + apply in_map_iff in Member as (j & <- & _).
      split; [reflexivity|apply report_skips].
Qed.


Definition report_edges form code table ks :=
  forall k, In k ks ->
    checked_edge weaker table (on_failure form) (label_pc code (check_fail_label patch_cx k)) = true.

Theorem reports_checked form code body rows ks :
  code = patch_prefix ++ body ++ writes_after form ks ->
  body_names body ks ->
  body <> [] -> hd_error rows = Some (Some starts) ->
  (forall table pc, report_edges form code table ks ->
     segment (twin_bounds form) code patch_cx table pc starts body rows None) ->
  abi_table (twin_bounds form) code patch_entry patch_cx (report_table form body rows ks) = true.
Proof.
  intros Layout Names Nonempty First Main. unfold report_table.
  eapply graph_checked.
  - rewrite reported_function. exact Layout.
  - exists (main_fragment body rows). split; [now left|now split].
  - now apply report_names.
  - intros f [<-|Member]; [now split|].
    apply in_map_iff in Member as (k & <- & _). apply report_open.
  - intros f [<-|Member].
    + intros table Edges pc _. apply Main.
      intros k Inside. apply (Edges (report_fragment form k)). right. now apply in_map.
    + apply in_map_iff in Member as (k & <- & _). apply report_proved.
Qed.
