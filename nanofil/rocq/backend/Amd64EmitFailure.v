(** We prove that every bounds failure reaches a
    checked path to the runtime reporter. A function
    that omitted the thread link on entry must link
    its frame before the call. The reporter consumes
    the failure, so the trap instruction after the
    call has no incoming edge. *)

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
  Amd64AllocatedHome Amd64EmitFrame Amd64EmitBudget Amd64EmitStack RegsProof Amd64EmitHomes Amd64EmitSetup Amd64EmitSaves Amd64EmitHeader Amd64EmitInitialize Amd64EmitRestore Amd64EmitExit.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


(** ## Linking only on failure

    A function that already linked its frame needs
    no instructions here. Otherwise the handler
    recovers the thread in RSI and uses RDX for
    the header stores. *)

Definition panic_rows rc :=
  if rc_framed rc then []
  else Some (frame_state rc) :: repeat (Some (exit_thread rc)) 6.

Lemma panic_link a code table rc n :
  active_frame a rc n ->
  sequence_ok a code (rc_cx rc) table (frame_state rc) (rpanic_link rc) (panic_rows rc)
    (Some (frame_state rc)).
Proof.
  intro Active. unfold rpanic_link, panic_rows. destruct (rc_framed rc); [apply sequence_nil|].
  refine (sequence_join _ _ _ _ _ _ _ _ _ (repeat (Some (exit_thread rc)) 6) _
    (exit_reload _ _ _ _ _ Active) _).
  eapply sequence_weaken; [|apply exit_drops_thread].
  apply (link_header a code table rc n (exit_thread rc) "rsi" RSI "rdx" RDX).
  - exact Active.
  - exact (initial_header _ _ (exit_thread rc) (active_ready _ _ _ Active) eq_refl eq_refl).
  - apply exit_knows_thread.
  - reflexivity.
  - reflexivity.
Qed.

(** ## Closing the path

    The checker accepts blank rows for unreachable
    instructions. We append such rows only after a
    sequence that has no fallthrough and disallow
    labels in the added code. *)

Lemma unreachable_after a code cx table k ls rows dead :
  sequence_ok a code cx table k ls rows None ->
  Forall instruction_only dead ->
  sequence_ok a code cx table k (ls ++ dead) (rows ++ blanks dead) None.
Proof.
  intros [Inst Head Run] NoEntry. constructor.
  - now apply Forall_app.
  - destruct rows; [contradiction|exact Head].
  - intro pc. destruct (Run pc) as [Size Checked]. split.
    + now rewrite !length_app, Size, blanks_length.
    + rewrite !placed_append. intros [Here _] [At _] _.
      destruct (Checked Here At I) as [Start Body].
      split; [exact Start|]. now rewrite arrival_split, Body, arrival_blanks.
Qed.

Definition reporter_lines rc kind :=
  [ins "mov" "q" [reg "rax";reg "rdi"];
   ins "mov" "q" [reg "rcx";reg "rsi"];
   ins "lea" "q" [rip (check_origin_label (cx_name (rc_cx rc)) kind);reg "rdx"];
   ins0 "call" [plt "filc_optimized_access_check_fail"]].

Lemma scratch_move a code cx table pc k s d src dst :
  spells s src -> spells d dst -> known_reg (words k) dst = None ->
  segment a code cx table pc k [ins "mov" "q" [reg s;reg d]] [Some k] (Some k).
Proof.
  intros From To Empty. eapply segment_weaken.
  - exact (full_move _ _ _ _ _ _ _ _ _ _ From To).
  - now apply drop_register.
Qed.

Theorem run_reporter a code table rc kind :
  let k := frame_state rc in
  sequence_ok a code (rc_cx rc) table k (reporter_lines rc kind) (repeat (Some k) 4) None.
Proof.
  intro k. unfold reporter_lines. cbn [repeat].
  eapply (sequence_cons _ _ _ _ _ _ k); [exact I| |].
  - intro pc. apply (scratch_move _ _ _ _ _ _ _ _ RAX RDI); reflexivity.
  - eapply (sequence_cons _ _ _ _ _ _ k); [exact I| |].
    + intro pc. apply (scratch_move _ _ _ _ _ _ _ _ RCX RSI); reflexivity.
    + eapply (sequence_cons _ _ _ _ _ _ k); [exact I| |].
      * intro pc. apply (scratch_origin _ _ _ _ _ _ _ _ RDX); reflexivity.
      * apply sequence_one; [exact I|]. intro pc. eapply segment_stop, explain_local. reflexivity.
Qed.


(** ## The list of handlers

    The exceptional exit and every bounds failure
    require the same saved words. They all end the
    current invocation. The proof therefore works
    for any list of check kinds and in any order. *)

Definition failure_node rc kind :=
  node (check_fail_label (rc_cx rc) kind) (frame_state rc)
    (rpanic_link rc ++ reporter_lines rc kind ++ [ins0 "ud2" []])
    (panic_rows rc ++ repeat (Some (frame_state rc)) 4 ++ [None]).

Definition exception_node rc :=
  node (special_label (rc_cx rc) "exc") (frame_state rc)
    (rexc_exit_lines rc Plan.Registers) (exit_rows rc).

Definition exit_nodes rc kinds := exception_node rc :: map (failure_node rc) kinds.

Lemma failure_code rc kind :
  fragment_code (failure_node rc kind) = rcheck_fail_block rc kind.
Proof.
  unfold fragment_code, failure_node, node. cbn [frag_name frag_body frag_gap].
  now rewrite app_nil_r.
Qed.

Lemma exit_code rc kinds :
  flat_map fragment_code (exit_nodes rc kinds) =
    label (special_label (rc_cx rc) "exc") ::
      rexc_exit_lines rc Plan.Registers ++ flat_map (rcheck_fail_block rc) kinds.
Proof.
  unfold exit_nodes. cbn [flat_map]. unfold fragment_code at 1.
  cbn [exception_node node frag_name frag_body frag_gap app]. rewrite app_nil_r.
  f_equal. f_equal. induction kinds; [reflexivity|].
  cbn [map flat_map]. now rewrite failure_code, IHkinds.
Qed.

Lemma exit_start rc kinds f :
  In f (exit_nodes rc kinds) -> frag_start f = frame_state rc.
Proof.
  intros [<-|Here]; [reflexivity|].
  apply in_map_iff in Here as (k & <- & _). reflexivity.
Qed.

Lemma failure_sequence a code table rc n kind :
  active_frame a rc n ->
  let f := failure_node rc kind in
  sequence_ok a code (rc_cx rc) table (frag_start f) (frag_body f) (frag_rows f) None.
Proof.
  intros Active f. unfold f, failure_node, node. cbn [frag_start frag_body frag_rows].
  eapply sequence_join; [exact (panic_link _ _ _ _ _ Active)|].
  exact (unreachable_after _ _ _ _ _ _ _ [ins0 "ud2" []] (run_reporter _ _ _ _ _)
      (Forall_cons (ins0 "ud2" []) I (Forall_nil _))).
Qed.

Theorem exit_sequences a code table rc n kinds out :
  active_frame a rc n -> sequence_chain a code (rc_cx rc) table (exit_nodes rc kinds) out.
Proof.
  intro Active. unfold exit_nodes, exception_node.
  apply start_node; [apply sequence_closed; exact (exceptional_exit _ _ _ _ _ Active)|].
  induction kinds as [|k ks IH]; [exact I|]. cbn [map].
  split; [reflexivity|]. split; [|exact IH]. apply sequence_closed.
  exact (failure_sequence _ _ _ _ _ k Active).
Qed.
