(** A checked atomic update can stop if the runtime runs out of memory
    while allocating a box. The completed [[check]] rules out another
    access failure, including on a comparison that misses. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditRegisters Amd64AuditTransfer Amd64File
  Amd64Checks Located Gimso SelectTerms SelectRep SelectFile SelectDriver SelectRuntime SelectRetained
  SelectFootprint SelectPoll SelectAtomicUpdate SelectRouting.
From Backend Require SelectExternal.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Theorem invoke_update_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md {rt code}
    (a : addresses rt code) (mode : routing a) ge lo cut rep c l pc v cas :
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c in
  let name := update_name cas in let outer := call_machine c in
  SelectRuntime.ready w md c -> honest w rt -> compiles_to_amd64 md code -> returns_outside a c /\ services mode w md c ->
  represents_memory w v (lc_mem l) -> coherent v (lock_state w (bytes v) (tls outer)) ->
  limit outer - (if cas then 16 else 0) <= stack v <= stack outer -> stack v mod 16 = 0 -> reg64_at v RDI = tls outer ->
  reaches mode c pc v -> nth_error code pc = Some (ins0 "call" [plt name]) ->
  (checked_input w name v -> borrows w c name v ->
    match call_helper rt name v with
    | None => helper_stop rt name v = Some Exhausted
    | Some t => borrowed_storage w c name v t -> reaches mode c (S pc) t ->
        exists next, lreachable ge lo l next /\ run (cut (S pc)) next (S pc) t
    end) -> run false l pc v.
Proof.
  intros run name outer Ready H Comp Out Hist Lock Range Align Thread Reach Here Done.
  assert (Site : SelectRuntime.site outer name v).
  { split; [unfold name; destruct cas; [exact Range|rewrite Z.sub_0_r in Range; exact Range]|]. split; [exact Align|]. split; [now left|].
    right. left. unfold name,partial,partial_helpers. do 3 right. destruct cas; [right|]; now left. }
  assert (Runtime : SelectExternal.runtime_name name = true) by (unfold name; destruct cas; reflexivity).
  destruct (call_loan_by w md c a mode pc name v (lc_mem l) H Comp Out Reach Here Runtime
    ltac:(unfold name,reporter;destruct cas;simpl;intuition discriminate) Hist Site Lock
    ltac:(unfold name; destruct cas; intros Bad; discriminate)) as [Valid Loan].
  assert (Input : checked_input w name v) by (unfold name in *; destruct cas; exact Valid).
  specialize (Done Input Loan).
  pose proof (SelectExternal.compiled_external md code name Comp Runtime) as External.
  eapply routed_line; [exact Here|eapply runtime_here; [exact Here|exact External|exact Runtime]| |].
  - exists (Basic (Invoke name)). split.
    + unfold file_decode. change (local_call _ _) with (label_pc code name). rewrite External.
      unfold name. destruct cas; reflexivity.
    + intros p n r Touch. injection Touch as <- <- <-. left.
      eapply return_slot; [exact (initial_call _ _ _ Ready)|fold outer; destruct cas; lia].
  - intro h. pose proof (external_plt a h pc name v External ltac:(unfold name; destruct cas; discriminate) ltac:(unfold name; destruct cas; discriminate)) as Step.
    assert (No : reporter_reason name = None) by (unfold name; destruct cas; reflexivity).
    rewrite No in Step. unfold helper_result,ins0 in Step. destruct (call_helper rt name v) as [t|] eqn:Call.
    + rewrite Step. apply (Done (borrowed_ok _ _ H _ _ _ _ Input Loan Call)).
      eapply reach_step; [exact Reach|exact Here|eapply runtime_here; eassumption|exact Step].
    + unfold without_return,runtime_stop in Step. rewrite Done in Step. rewrite Step. now left.
Qed.
