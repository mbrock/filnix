(** Free passes a single pointer in registers. The [[thunk]] returns
    directly to the exception test. We attach the IR step to the return
    so the test sees the same allocation history as the caller. *)
From Backend Require FixedSender History BufferedAccess BufferedBase BufferedFrame BufferedSegment BufferedOrigin SelectRuntime
  RootDelivery RootSegment BufferEntry Ledger BufferedFreeExit.
From Stdlib Require Import String List Arith Relations Lia ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Machine Amd64Memory Amd64Word Amd64Flow Amd64Procedure
  Amd64ProcedureLoop Amd64LoopGuard Amd64AuditCompiler Located LocatedAllocation Gimso SelectRep SelectLayout
  Amd64File SelectFile SelectFragment SelectDriver SelectInv SelectRoutes SelectResult SelectReservation
  OpenIR OpenLocated SelectImport SelectThunkExit SelectImportExit SelectImportResume SelectImportResult SelectOutsideCall SelectImportLane
  SelectStack SelectRouting SelectImportSegment SelectReturn SelectCall.
Import ListNotations.
Local Open Scope nat_scope.

(** The void result leaves the child in the same frame. The caller
    chooses how to extend its execution from the restored registers. *)
Definition restart w md os {rt} (a : addresses rt (output_lines os)) ge c root
    (routed : function_call -> lconfig -> nat -> machine -> Prop) (after : lconfig -> Prop) l call parent u last :=
  forall m st y, let next := resume_at l call m st in
  (exists x, site os md x next last) -> item_start os md last ->
  lstep ge (layout_of md) l next -> after next -> History.paid w (lc_mem l) m -> Ledger.account w (call_memory c) m ->
  balance w true c (lc_frame l) (lc_callers l) m -> frame_ready next -> FixedSender.backed c y ->
  active_frame w md os a root parent next y -> SelectRetained.resident w md c next y ->
  SelectLocalState.live w md c next y -> (forall x, BufferedFrame.window c root x -> bytes y x = bytes u x) ->
  routed c next last y.

Section Return.
Context {after : lconfig -> Prop}.
Context {E : OpenIR.effect} {result : FileCall.exit_contract} (Local : local_exit result).
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (c root : function_call) (mode : routing a).
Let lo := layout_of md.
Let cut := cuts os md.
Context (routed : function_call -> lconfig -> nat -> machine -> Prop).
Let run := run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo cut routed c.

Theorem leave parent rc resume l call out exit pc v u :
  let moves := rfast_result rc Registers (SelectCall.channel None) in
  let last := resume + length moves in
  BufferedBase.root c root -> (exists apc, line_at a (caller_pc (call_machine root)) = Some apc) ->
  Ledger.account w (call_memory c) (lc_mem l) ->
  balance w true c (lc_frame l) (lc_callers l) (lc_mem l) ->
  (forall x, BufferedFrame.window c root x -> bytes v x = bytes u x) ->
  stays mode fast_line v -> straight md os resume moves ->
  ordinary_cut os md last -> (forall m st, exists y, site os md y (resume_at l call m st) last) ->
  straight md os exit SelectThunkExit.epilogue -> label_pc (output_lines os) out = Some exit ->
  straight md os pc [fast_line;ins0 "jmp" [sym out]] ->
  restart w md os a ge c root routed after l call parent u last ->
  fragment result a root ge lo (fun dst last z => dst = None /\ last = l /\
    fragment result a root ge lo (fun jmp here y => jmp = Some (Named out) /\ here = l /\
      fragment result a root ge lo (fun ret at_ret t => ret = Some (Resume resume) /\ at_ret = l /\
       (forall x, BufferedFrame.window c root x -> bytes t x = bytes v x) /\
       BufferedFreeExit.resumed (result:=result) (after:=after) w md os a ge c root l call t parent rc resume)
      SelectThunkExit.epilogue exit here y) [ins0 "jmp" [sym out]] (S pc) last z) [fast_line] pc l v ->
  run (cut pc) l pc v.
Proof.
  intros moves last Root (apc & Word) Account Reserve Sent Stay [Tail Quiet] [Cut Start] Site [End Clear] Label [Pair No] Restart FastRun.
  destruct (placed_split _ pc [fast_line] [ins0 "jmp" [sym out]] Pair) as [Fast Jump].
  rewrite Nat.add_1_r in Jump. unfold cut. rewrite No by (cbn; lia).
  destruct (BufferedSegment.adapter_fragment Local c root a ge lo _ _ _ _ _ apc Root Word FastRun) as [Safe Step].
  specialize (Fast 0 _ eq_refl). rewrite Nat.add_0_r in Fast.
  eapply routed_line; [exact Fast|exact Stay|exact Safe|]. intro h. specialize (Step h).
  destruct (file_step a h pc fast_line v) as [[[j|why] t]|] eqn:Go; unfold fast_line,ins in Go; rewrite Go; try exact Step.
  destruct Step as (mid & Path & [[-> (_ & -> & More)]|(dst & _ & Bad & _)]); [|discriminate].
  exists l. split; [apply rt_refl|]. rewrite No by (cbn; lia).
  refine (RootSegment.placed_local mode c ge lo cut routed _ (S (S pc)) l _ [ins0 "jmp" [sym out]] (S pc) l t
    ltac:(intros line [<-|[]] u'; apply ordinary_here; discriminate) (rt_refl _ _ _) Jump ltac:(cbn; lia) ltac:(intros; lia)
    (BufferedSegment.adapter_fragment Local c root a ge lo _ _ _ _ _ apc Root Word More)).
  intros dst mid z j _ (-> & -> & Ret) At. change (label_pc (output_lines os) out = Some j) in At.
  rewrite Label in At. injection At as <-.
  refine (RootDelivery.before_result_by (OutsideStep:=E) a c ge lo cut routed result mode SelectThunkExit.epilogue exit l z _ _ _ End Clear
    (BufferedSegment.adapter_fragment Local c root a ge lo _ _ _ _ _ apc Root Word Ret) _).
  - intros line [<-|[<-|[<-|[<-|[<-|[]]]]]] v'; apply ordinary_here; discriminate.
  - unfold SelectThunkExit.epilogue. repeat constructor.
  - intros dst mid r j (-> & -> & Same & m & StepIR & Paid & Kept & After & Frame & Read) To.
    change (j = resume) in To. subst j. set (next := resume_at l call m (refresh (lf_store (lc_frame l)) r)) in *.
    exists next. split; [apply rt_step; now apply located_core|].
    unfold cut. rewrite Quiet by (unfold moves; cbn; lia).
    refine (RootSegment.segment_local mode c ge lo cut routed _ last next _ moves resume next r
      (result_stays mode rc 0%Z (General (Plain None))) (rt_refl _ _ _) Tail eq_refl ltac:(intros; apply Quiet; lia)
      (BufferedSegment.adapter_fragment Local c root a ge lo _ _ _ _ _ apc Root Word Read)).
    intros dst mid y j _ (-> & -> & B & Map & State & Roots & Live) Target.
    cbn [SelectFragment.destination] in Target. subst j. split; [exact Cut|].
    refine (Restart _ _ y (Site _ _) Start StepIR After Paid (Ledger.advance _ _ _ _ Account Paid) (Kept Reserve) Frame Map State Roots Live _).
    intros x Range. now rewrite B,Same,Sent by assumption.
Qed.
End Return.
