(** We prove that a poll can transfer control to
    its continuation through either the fast or slow
    path. The destination can ask for facts about the
    stack and callee-saved registers. The call to the
    runtime can destroy every caller-saved register. *)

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
  Amd64AllocatedHome Amd64EmitFrame Amd64EmitBudget Amd64EmitStack RegsProof Amd64EmitHomes Amd64EmitSetup Amd64EmitSaves Amd64EmitHeader Amd64EmitInitialize Amd64EmitRestore Amd64EmitExit Amd64EmitFailure.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


(** ## The poll contract

    The fast path reads the thread state and branches
    to a local label. The slow path passes the thread
    and a source location to the runtime. Both paths
    need the saved thread pointer. *)

Record ready_poll rc k : Prop := {
  poll_header : header_available rc k;
  poll_thread : known_slot (words k) (stack_position (thread_offset rc)) = Some (Origin RDI 0);
  poll_caller : forall r, In r caller_saved -> known_reg (words k) r = None
}.

Definition poll_input k := with_thread k RDI.

Lemma poll_test a code cx table pc k :
  segment a code cx table pc (poll_input k)
    [ins "test" "b" [imm 14;mem thread_state "rdi"]] [Some (poll_input k)] (Some (poll_input k)).
Proof. apply segment_next, explain_local. reflexivity. Qed.

Lemma jump_clear a code cx table pc k name :
  checked_edge weaker table k (label_pc code name) = true ->
  segment a code cx table pc k [ins0 "jz" [sym name]] [Some k] (Some k).
Proof.
  intro Target. apply (segment_test _ _ _ _ _ _ _ _ name); [destruct k; apply explain_local; reflexivity|exact Target].
Qed.

Lemma after_poll rc k :
  ready_poll rc k ->
  weaker (Knowledge (forget (words (poll_input k)) caller_saved) (claims (poll_input k))) k = true.
Proof.
  intro Ready. apply knowledge_order. split; [split|apply incl_refl].
  - intros r o Known. cbn [words forget known_reg].
    destruct (existsb (gpr_eqb r) caller_saved) eqn:Caller.
    + apply existsb_exists in Caller as (q & Here & Same).
      apply gpr_eqb_eq in Same. subst q. rewrite (poll_caller _ _ Ready _ Here) in Known.
      discriminate.
    + unfold poll_input, with_thread. rewrite track_other; [exact Known|].
      intros ->. discriminate.
  - intros d o Hit. exact Hit.
Qed.

Lemma call_poll a code cx table pc rc k :
  ready_poll rc k ->
  segment a code cx table pc (poll_input k) [ins0 "call" [plt "filc_pollcheck_slow"]]
    [Some (poll_input k)] (Some k).
Proof.
  intro Ready. apply segment_next. eapply explain_less; [|exact (after_poll _ _ Ready)].
  apply explain_local. reflexivity.
Qed.


(** ## Assembling the two paths

    The fast branch reaches a label after the last
    store. A returning helper falls through that
    label after the origin update. We check the
    instructions up to the label here and leave
    its placement to the control flow proof. *)

Definition poll_lines cx target :=
  slot_load cx KThread "rdi" ++
  [ins "test" "b" [imm 14;mem thread_state "rdi"];
   ins0 "jz" [sym target];
   ins "lea" "q" [rip (origin_label (cx_name cx) "n");reg "rsi"];
   ins0 "call" [plt "filc_pollcheck_slow"]] ++ origin_store cx "c".

Definition poll_rows k :=
  [Some k;Some (poll_input k);Some (poll_input k);Some (poll_input k);
   Some (poll_input k);Some k;Some k].

Lemma poll_expansion cx from tag :
  let target := local_label cx from tag "poll" in
  rpollcheck cx from tag = poll_lines cx target ++ [label target].
Proof.
  intro target. unfold rpollcheck, poll_lines. now rewrite <- !app_assoc.
Qed.

Lemma caller_rdi : In RDI caller_saved.
Proof. cbn [caller_saved In]. tauto. Qed.

Theorem certified_poll a code table rc n k target :
  active_frame a rc n -> ready_poll rc k ->
  checked_edge weaker table k (label_pc code target) = true ->
  sequence_ok a code (rc_cx rc) table k (poll_lines (rc_cx rc) target) (poll_rows k) (Some k).
Proof.
  intros Active Ready Edge.
  pose proof (poll_header _ _ Ready) as Header.
  assert (ToLabel : checked_edge weaker table (poll_input k) (label_pc code target) = true).
  { eapply stronger_edge; [|exact Edge]. apply drop_register.
    exact (poll_caller _ _ Ready _ caller_rdi). }
  pose proof (reload_thread a code table rc n k "rdi" RDI Active (proj1 Header) eq_refl
    (poll_thread _ _ Ready)) as First.
  unfold poll_rows, poll_lines.
  refine (sequence_join _ _ _ _ _ _ _ _ _ (tl (poll_rows k)) _ First _).
  cbn [poll_rows tl app].
  eapply (sequence_cons _ _ _ _ _ _ (poll_input k)); [exact I|intro pc; apply poll_test|].
  eapply (sequence_cons _ _ _ _ _ _ (poll_input k)); [exact I|intro pc; now apply jump_clear|].
  eapply (sequence_cons _ _ _ _ _ _ (poll_input k)); [exact I| |].
  - intro pc. apply (scratch_origin _ _ _ _ _ _ _ _ RSI); [reflexivity|].
    unfold poll_input, with_thread. rewrite track_other by discriminate.
    apply (poll_caller _ _ Ready). cbn [caller_saved In]. tauto.
  - eapply (sequence_cons _ _ _ _ _ _ k); [exact I| |].
    + intro pc. exact (call_poll _ _ _ _ _ _ _ Ready).
    + exact (write_origin _ _ _ _ _ _ "rax" RAX Active Header eq_refl
        (poll_caller _ _ Ready _ (or_introl eq_refl))).
Qed.
