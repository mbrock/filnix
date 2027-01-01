(** A library thunk returns to the fixed child, not to the variadic
    function that supplied the packet. The child's frame pointer
    recovers its stack level after the thunk restores the registers. *)
From Stdlib Require Import List ZArith Relations Lia.
From Nanofil Require Import Syntax Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Flow Amd64Procedure
  Amd64ProcedureLoop Amd64LoopGuard Amd64File Amd64AuditCompiler Located Gimso SelectTerms SelectRep
  SelectRuntime SelectDriver SelectInv SelectRouting SelectLayout SelectRoutes SelectCall SelectReturn
  SelectImportLane SelectImportResult SelectImportExit SelectOutsideCall SelectThunkExit SelectReservation OpenIR OpenLocated.
From Backend Require BufferedAccess BufferedFrame BufferedSegment BufferedSplitDelivery BufferEntry
  ConvertedChild ConvertedCut ConvertedInvoke ConvertedDelivery ConvertedScalar RemoteReplay MissEntry
  SelectImportSegment LinkedIR Ledger History RootDelivery SelectRun.
Import ListNotations.
Local Open Scope nat_scope.

Section Child.
Context (E : OpenIR.effect) (w : world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (mode : routing a) (ge : genv)
  (c : function_call) (ys : list Values.word) (call : call_site).
Let result := ConvertedDelivery.returned E w ge call.
Let combined := ConvertedChild.combined E w md os a mode ge c ys call.
Let nested := ConvertedInvoke.nested E w md os a ge c ys.
Let replay := RemoteReplay.replay LinkedIR.E_boundary md ge c ys.
Let lo := layout_of md.
Let cut := cuts os md.

(** The library pays for the change in memory. Both executions take
    the same external step, leaving the pending result in the parent
    untouched while the child receives its own result. *)
Theorem leave K ro words ctx root parent rc dest pop resume l site0 exit y u m entry child xs o :
  let last := resume + length (release pop ++ rfast_result rc Registers (channels_of dest)) in
  program_ok md ge -> MissEntry.entry w md c K ro call ys words ctx ->
  ConvertedCut.anchor w md os a c ys root u -> ConvertedInvoke.direct md c root l u ->
  active_frame w md os a root parent l u -> (forall b, lf_at (lc_frame l) <> Enter b None) ->
  RemoteReplay.replay E md ge c ys l -> replay l -> Ledger.account w (call_memory c) (lc_mem l) ->
  LinkedIR.accepted E ge site0 xs (lc_mem l) o m -> History.paid w (lc_mem l) m ->
  (forall x, BufferedFrame.window c root x -> bytes child x = bytes u x) ->
  SelectImportSegment.straight md os resume (release pop ++ rfast_result rc Registers (channels_of dest)) ->
  ordinary_cut os md last -> (forall m st, exists y, site os md y (resume_at l site0 m st) last) ->
  SelectImportSegment.straight md os exit SelectThunkExit.epilogue ->
  (24 <= stack entry)%Z -> (limit (call_machine root) - stack_slack + 24 <= stack entry <= stack (call_machine root))%Z ->
  line_at a (caller_pc entry) = Some resume ->
  saved_words entry y /\ BufferedSplitDelivery.back_by replay (OutsideStep:=E) (result:=result)
    w md os a ge c root parent rc dest pop resume l site0 (unwind entry y) m child ->
  run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo cut combined c (cut exit) l exit y.
Proof.
  intros last Program Miss Anchor Direct State Exec Actual Replay Account Safe Paid Same Straight Cut Site
    [At Quiet] Low Range Addr [Saved Done].
  destruct (proj2 Safe (conj (proj1 Replay) (proj1 (proj2 Replay)))) as [_ _ [Fit Empty] Persist _].
  destruct (ConvertedChild.setup _ _ _ a _ _ _ _ _ _ _ _ _ Miss Anchor) as [Setup (apc & PC & Here)].
  pose proof (ConvertedChild.local_exit E w ge call) as Local.
  pose proof (BufferedAccess.private_root _ _ _ _ Setup) as Root.
  assert (Word : line_at a (caller_pc (call_machine root)) = Some apc) by now rewrite PC.
  apply as_tree. refine (SelectRun.carry_path a E E _ _ result result ge lo c cut (rep os md nested) combined l _ l exit y
    (fun _ _ _ _ _ h => h) _ (fun _ _ _ _ _ h => h) _ (rt_refl _ _ _)).
  { intros. right. now left. }
  apply as_tree.
  pose proof (return_to_caller (result:=result) a root ge lo l exit resume entry y Low Range Saved Addr) as Ret.
  pose proof (BufferedSegment.adapter_fragment Local c root a ge lo _ _ _ _ _ apc Root Word Ret) as Run.
  refine (RootDelivery.before_result_by (OutsideStep:=E) a c ge lo cut (rep os md nested) result mode
    SelectThunkExit.epilogue exit l y _ _ _ At Quiet Run _).
  - intros line [<-|[<-|[<-|[<-|[<-|[]]]]]] v; apply ordinary_here; discriminate.
  - unfold SelectThunkExit.epilogue. repeat constructor.
  - intros dst mid r j (-> & -> & ->) To. change (j = resume) in To. subst j.
    refine (BufferedSplitDelivery.resume_by Local w md os a ge c root mode parent rc pop resume l site0 _ u m child dest
      replay nested Root (ex_intro _ apc Word) _ Same Straight Cut Site Done).
    intros st z next Start Positioned Step After Ready Bank Map Current Roots Live Bytes.
    pose proof (ConvertedScalar.level md parent l u (here _ _ _ _ _ _ _ _ State) Exec) as Before.
    pose proof (ConvertedScalar.level md parent next z (here _ _ _ _ _ _ _ _ Current) ltac:(intros; discriminate)) as Level.
    destruct Direct as (lf & pd & pl & rc0 & CS & Name & Plan & Ctx & Fixed & Depth).
    split; [reflexivity|]. split; [change (lc_callers l <> []); congruence|].
    split; [exact (RemoteReplay.advance _ _ _ _ _ _ _ Program (proj1 (proj1 Miss)) Actual Step Persist Fit Empty)|].
    split; [exact After|]. split; [exact (Ledger.advance _ _ _ _ Account Paid)|].
    split; [exact Bank|]. split; [exact Map|]. split; [exact Roots|]. split; [exact Live|]. split; [exact Start|].
    exists root. split; [exact (ConvertedChild.keep _ _ _ _ _ _ _ _ _ Anchor Bytes)|].
    split; [apply running; eauto|]. exists lf,pd,pl,rc0. rewrite Level,<- Before.
    exact (conj CS (conj Name (conj Plan (conj Ctx (conj Fixed Depth))))).
Qed.
End Child.
