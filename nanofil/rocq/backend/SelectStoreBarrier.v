(** The collector may need to mark the object that a new pointer
    names. If the pointer has no [[lower]] or the collector is idle,
    the processor skips the call. Either way the program can reload
    the same array address from the stack. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditCompiler Amd64StaticUsesLines Amd64LoopGuard
  Amd64Barrier Amd64Labels Located LocatedAllocation Gimso SelectTerms SelectRep SelectStack SelectInv
  SelectDriver SelectReturn SelectRuntime SelectRetained SelectRuntimePoll SelectPoll SelectCopy SelectFile
  SelectFragment SelectMoves SelectStoreState SelectStoreSlow SelectStoreMoves SelectRoutes SelectBarrier.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma thread_length cx : List.length (slot_load cx KThread "rdi") = 1%nat.
Proof. unfold slot_load,with_slot. destruct (slot cx KThread); reflexivity. Qed.

Theorem lower_barrier_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt os} (a : addresses rt (output_lines os)) c ge (mode : routing a) rep pc u
    w md K ro arrays s f st locals cs b ins j m fuel pl rc base block index v addr :
  let code := output_lines os in let cut := cuts os md in let l := at_inst f st locals cs b ins j m fuel in
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge (layout_of md) cut rep c in
  store_site_by a mode w md c f pl rc base m -> pending_store a w md c s l base ro K arrays u -> lower_form rc s u v ->
  unique_labels code = true -> reaches mode c pc u ->
  placed_at code pc (rpointer_store_effect rc block index v addr LowerBarrier) ->
  (forall i, (pc < i < pc+9)%nat -> cut i = false) ->
  (forall t K', reaches mode c (pc+9)%nat t -> pending_store a w md c s l base ro K' arrays t ->
    frame_words rc s u t -> run (cut (pc+9)%nat) l (pc+9)%nat t) -> run false l pc u.
Proof.
  intros code cut l run Site Pending Form Labels Reach Here Inside Done.
  pose proof (site_ready_by _ _ _ _ _ _ _ _ _ _ Site) as Ready.
  pose proof (site_honest_by _ _ _ _ _ _ _ _ _ _ Site) as Honest.
  set (done := local_label (rc_cx rc) block index "nobarrier").
  change (placed_at code pc (rlower_load rc v "rsi" ++ tests done ++ slot_load (rc_cx rc) KThread "rdi" ++
    [ins0 "call" [plt barrier_helper];label done])) in Here.
  eapply load_lower_by; [exact Site|exact Pending|exact Form|exact Reach|exact Here|].
  intros t At Tail State Bytes. rewrite Inside by lia.
  destruct (placed_split _ _ _ _ Tail) as [Test Slow].
  change (List.length (tests done)) with 5%nat in Slow.
  destruct (placed_split _ _ _ _ Slow) as [_ Pair]. rewrite thread_length in Pair.
  destruct (placed_cons _ _ _ _ Pair) as [_ Last]. destruct (placed_cons _ _ _ _ Last) as [Label _].
  pose proof (local_target _ _ _ Labels Label) as Target.
  replace (S (S (S pc + 5 + 1))) with (pc+9)%nat in Target by lia.
  eapply (barrier_tests_by a mode ge (layout_of md) cut rep c l w); [exact At|exact Test|exact Target|
    intros; apply Inside; lia|exact Honest|exact (history_at _ _ _ _ _ _ _ _ (retained _ _ _ _ _ _ _ _ _ _ _ State))|].
  intros i y Route Arrive B M R.
  assert (Y : pending_store a w md c s l base ro K arrays y).
  { eapply scratch_store; [exact Ready|exact State|exact B|exact M|]. intros. now apply R. }
  destruct Route as [->| ->].
  - apply (Done y K Arrive Y). unfold frame_words,contents. intros. now rewrite B,Bytes.
  - rewrite Inside by lia. eapply load_thread_by; [exact Site|exact Y|exact Arrive|exact Slow|].
    intros Start Lines Arg TLS. rewrite Inside by lia.
    destruct (placed_cons _ _ _ _ Lines) as [Call Rest]. destruct (placed_cons _ _ _ _ Rest) as [End _].
    eapply slow_store_by; [exact Site|exact Arg|exact TLS|now right|exact Start|exact Call|].
    intros z K' arr Reached After Words _ Same. specialize (Same eq_refl). subst arr.
    rewrite Inside by lia. eapply label_next_by; [exact Reached|exact End|].
    replace (S (S (S (S pc + 5)))) with (pc+9)%nat by lia. intro Finish.
    apply (Done z K' Finish After). intros d Range. rewrite (Words d Range). unfold contents. cbn [bytes set_reg]. now rewrite B,Bytes.
Qed.

(** In a single file the processor follows the file schedule at each step. *)
Definition lower_barrier {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt os} (a : addresses rt (output_lines os)) c ge hs :=
  @lower_barrier_by OutsideStep result rt os a c ge (FileRun a hs).
