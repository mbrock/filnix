(** A checked atomic update can stop if the runtime runs out of memory
    while allocating a box. The completed [[check]] rules out another
    access failure, including on a comparison that misses. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Amd64AuditCompiler Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditRegisters Amd64AuditTransfer Amd64File
  Amd64Checks Located Gimso SelectTerms SelectRep SelectFile SelectDriver SelectRuntime SelectRetained
  SelectFootprint SelectPoll SelectAtomicUpdate SelectRouting.
From Backend Require SelectExternal.
From Backend Require BufferEntry PacketRoot PacketTransfer RootKind RootHelper.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Theorem invoke_update_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md {rt os}
    (a : addresses rt (output_lines os)) (mode : routing a) ge lo cut rep c l pc v cas :
  let run := run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo cut rep c in
  let name := update_name cas in let outer := call_machine c in
  PacketRoot.Generic.ready w md c -> honest w rt -> compiles_to_amd64 md (output_lines os) -> returns_outside a c /\ RootKind.support w md os a mode c ->
  represents_memory w v (lc_mem l) -> coherent v (lock_state w (bytes v) (tls outer)) ->
  limit outer - (if cas then 16 else 0) <= stack v <= stack outer -> stack v mod 16 = 0 -> reg64_at v RDI = tls outer ->
  reaches mode c pc v -> nth_error (output_lines os) pc = Some (ins0 "call" [plt name]) ->
  (checked_input w name v -> borrows w (PacketTransfer.physical c) name v ->
    match call_helper rt name v with
    | None => helper_stop rt name v = Some Exhausted
    | Some t => borrowed_storage w (PacketTransfer.physical c) name v t -> reaches mode c (S pc) t ->
        exists next, lreachable ge lo l next /\ run (cut (S pc)) next (S pc) t
    end) -> run false l pc v.
Proof.
  intros run name outer Ready H Comp Out Hist Lock Range Align Thread Reach Here Done.
  assert (Site : SelectRuntime.site outer name v).
  { split; [unfold name; destruct cas; [exact Range|rewrite Z.sub_0_r in Range; exact Range]|]. split; [exact Align|]. split; [now left|].
    right. left. unfold name,partial,partial_helpers. do 3 right. destruct cas; [right|]; now left. }
  assert (Runtime : SelectExternal.runtime_name name = true) by (unfold name; destruct cas; reflexivity).
  pose proof (SelectExternal.compiled_external _ _ _ Comp Runtime) as External.
  pose proof (runtime_here mode pc name v Here External Runtime) as Local.
  assert (Ordinary : ~ reporter name) by (unfold name,reporter; destruct cas; simpl; intuition discriminate).
  destruct (RootHelper.grant w md a mode c l pc v name Ready H Comp Out Reach Here Runtime
    ltac:(unfold name; destruct cas; discriminate) Ordinary Site Hist Lock
    ltac:(unfold name; destruct cas; intros Bad; discriminate)) as [Input Loan].
  specialize (Done Input Loan).
  eapply routed_line; [exact Here|exact Local| |].
  - exists (Basic (Invoke name)). split.
    + unfold file_decode. change (local_call _ _) with (label_pc (output_lines os) name). rewrite External.
      unfold name. destruct cas; reflexivity.
    + intros p n r Touch. injection Touch as <- <- <-. left. left.
      destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as
        (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & args & pl & rc & K & ro & _ & _ & _ & _ & (Low & _) & _).
      change (0 <= limit outer - stack_slack) in Low. fold (stack v) outer.
      pose proof (get_reg_range S64 RSP v) as Bound. fold (stack v) in Bound.
      unfold stack_slack in *. destruct cas; rewrite wrap_small by lia; lia.
  - intro h. pose proof (external_plt a h pc name v External ltac:(unfold name; destruct cas; discriminate)
      ltac:(unfold name; destruct cas; discriminate)) as Step.
    assert (No : reporter_reason name = None) by (unfold name; destruct cas; reflexivity).
    rewrite No in Step. unfold helper_result,ins0 in Step. destruct (call_helper rt name v) as [t|] eqn:Call.
    + rewrite Step. apply (Done (borrowed_ok _ _ H _ _ _ _ Input Loan Call)).
      eapply reach_step; [exact Reach|exact Here|exact Local|exact Step].
    + unfold without_return,runtime_stop in Step. rewrite Done in Step. rewrite Step. now left.
Qed.
