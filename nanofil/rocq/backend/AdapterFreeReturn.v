(** Free passes a single pointer in registers. The [[thunk]] returns
    directly to the exception test. We attach the IR step to the return
    so the test sees the same allocation history as the caller. *)
From Stdlib Require Import String List Arith Relations Lia ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Machine Amd64Memory Amd64Word Amd64Flow Amd64Procedure
  Amd64ProcedureLoop Amd64LoopGuard Amd64AuditCompiler Located LocatedAllocation Gimso SelectRep SelectLayout
  Amd64File SelectFile SelectFragment SelectDriver SelectInv SelectRoutes SelectResult SelectReservation
  OpenIR OpenLocated SelectImport SelectThunkExit SelectImportExit SelectImportResume SelectImportResult SelectOutsideCall SelectImportLane
  SelectStack SelectRouting SelectImportSegment SelectReturn SelectCall.
From Backend Require RootCut SelectRuntime SelectRun RootDelivery RootSaved RootCarry RootKind PacketRoot RootSegment RootPosition
  AdapterCases BufferEntry Ledger ImageOrigin.
From Backend Require AdapterFreeExit.
Import ListNotations.
Local Open Scope nat_scope.
Section Return.
Context {E : OpenIR.effect} {result : FileCall.exit_contract} (Local : local_exit result).
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (c root : function_call) (mode : routing a).
Let lo := layout_of md.
Let cut := cuts os md.
Let routed := AdapterCases.either E w md os a ge mode c.
Let run := run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo cut routed c.

Theorem leave parent rc resume l call out exit pc v initial start u :
  let moves := rfast_result rc Registers (SelectCall.channel None) in
  let last := resume + length moves in
  PacketRoot.adapter c = true -> RootCut.current w md os a ge true (RootKind.support w md os a mode) [] c root initial start u ->
  open_reached E md ge c l -> Ledger.account w (call_memory c) (lc_mem l) ->
  balance w true c (lc_frame l) (lc_callers l) (lc_mem l) ->
  (forall x, RootSaved.window c root x -> bytes v x = bytes u x) ->
  stays mode fast_line v -> straight md os resume moves ->
  ordinary_cut os md last -> (forall m st, exists y, site os md y (resume_at l call m st) last) ->
  straight md os exit SelectThunkExit.epilogue -> label_pc (output_lines os) out = Some exit ->
  straight md os pc [fast_line;ins0 "jmp" [sym out]] ->
  fragment result a root ge lo (fun dst last z => dst = None /\ last = l /\
    fragment result a root ge lo (fun jmp here y => jmp = Some (Named out) /\ here = l /\
      fragment result a root ge lo (fun ret at_ret t => ret = Some (Resume resume) /\ at_ret = l /\
       (forall x, RootSaved.window c root x -> bytes t x = bytes v x) /\
       AdapterFreeExit.resumed (result:=result) w md os a ge c root l call t parent rc resume)
      SelectThunkExit.epilogue exit here y) [ins0 "jmp" [sym out]] (S pc) last z) [fast_line] pc l v ->
  run (cut pc) l pc v.
Proof.
  intros moves last Adapter [Facts Outside Origin Program _ _ _ Base _ _ _ _ _] Actual Account Reserve Sent Stay [Tail Quiet] [Cut Start] Site [End Clear] Label [Pair No] FastRun.
  pose proof (RootCarry.setup _ _ _ _ _ _ Adapter _ Facts Base) as Setup.
  destruct (RootCarry.lookup _ _ _ _ _ _ Adapter _ Base) as (apc & Addr & Lookup).
  assert (Word : line_at a (caller_pc (call_machine root)) = Some apc) by now rewrite Addr.
  pose proof (RootSaved.root _ _ _ _ Setup) as Root.
  destruct (placed_split _ pc [fast_line] [ins0 "jmp" [sym out]] Pair) as [Fast Jump].
  rewrite Nat.add_1_r in Jump. unfold cut. rewrite No by (cbn; lia).
  destruct (RootSegment.adapter_fragment Local c root a ge lo _ _ _ _ _ apc Root Word FastRun) as [Safe Step].
  specialize (Fast 0 _ eq_refl). rewrite Nat.add_0_r in Fast.
  eapply routed_line; [exact Fast|exact Stay|exact Safe|]. intro h. specialize (Step h).
  destruct (file_step a h pc fast_line v) as [[[j|why] t]|] eqn:Go; unfold fast_line,ins in Go; rewrite Go; try exact Step.
  destruct Step as (mid & Path & [[-> (_ & -> & More)]|(dst & _ & Bad & _)]); [|discriminate].
  exists l. split; [apply rt_refl|]. rewrite No by (cbn; lia).
  refine (RootSegment.placed_local mode c ge lo cut routed _ (S (S pc)) l _ [ins0 "jmp" [sym out]] (S pc) l t
    ltac:(intros line [<-|[]] u'; apply ordinary_here; discriminate) (rt_refl _ _ _) Jump ltac:(cbn; lia) ltac:(intros; lia)
    (RootSegment.adapter_fragment Local c root a ge lo _ _ _ _ _ apc Root Word More)).
  intros dst mid z j _ (-> & -> & Ret) At. change (label_pc (output_lines os) out = Some j) in At.
  rewrite Label in At. injection At as <-.
  refine (RootDelivery.before_result_by (OutsideStep:=E) a c ge lo cut routed result mode SelectThunkExit.epilogue exit l z _ _ _ End Clear
    (RootSegment.adapter_fragment Local c root a ge lo _ _ _ _ _ apc Root Word Ret) _).
  - intros line [<-|[<-|[<-|[<-|[<-|[]]]]]] v'; apply ordinary_here; discriminate.
  - unfold SelectThunkExit.epilogue. repeat constructor.
  - intros dst mid r j (-> & -> & Same & m & StepIR & Paid & Kept & Reach & Replay & Frame & Read) To.
    change (j = resume) in To. subst j. set (next := resume_at l call m (refresh (lf_store (lc_frame l)) r)) in *.
    exists next. split; [apply rt_step; now apply located_core|].
    unfold cut. rewrite Quiet by (unfold moves; cbn; lia).
    refine (RootSegment.segment_local mode c ge lo cut routed _ last next _ moves resume next r
      (result_stays mode rc 0%Z (General (Plain None))) (rt_refl _ _ _) Tail eq_refl ltac:(intros; apply Quiet; lia)
      (RootSegment.adapter_fragment Local c root a ge lo _ _ _ _ _ apc Root Word Read)).
    intros dst mid y j _ (-> & -> & B & Map & State & Roots & Live) Target.
    cbn [SelectFragment.destination] in Target. subst j. split; [exact Cut|]. split; [reflexivity|]. split; [apply Site|].
    left. exists root. split.
    2: { split; [|exact (Ledger.advance _ _ _ _ Account Paid)].
      destruct Actual as (z0 & ini & first & Neg & Begin & Run). exists z0,ini,first. split; [exact Neg|].
      split; [exact Begin|eapply rt_trans; [exact Run|apply rt_step; now apply located_core]]. }
    constructor; try assumption.
    + unfold ImageOrigin.backed,ImageOrigin.lent. now rewrite Adapter.
    + unfold RootKind.anchor in Base |- *. rewrite Adapter in Base |- *.
      destruct Base as (pl & i & p & P & Eq & F & D & R & L & C & X & M & U & T & H & Keep).
      exists pl,i,p. repeat (split; [assumption|]). intros x Range. rewrite B,Same,Sent,Keep; assumption || reflexivity.
    + intros _ _. exact Frame.
    + left. split; [exact Start|apply running; eauto].
    + exact (Kept Reserve).
Qed.
End Return.
