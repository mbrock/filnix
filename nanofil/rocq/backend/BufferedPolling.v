(** An unconditional loop edge can run a [[poll]] even if the next
    block follows immediately. The same two paths through the helper
    apply when the emitter omits the final jump. *)
From Stdlib Require Import List Bool String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64Labels
  Amd64AuditInterface Amd64AuditOperand Amd64AuditWorld Amd64AuditCompiler Amd64Survives Amd64StaticUsesLines
  Amd64Compiled Amd64File Amd64EmitSetup Amd64FlightAdd Amd64AuditDecode Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile
  SelectLayout SelectEdges SelectFragment SelectCopy SelectMoves SelectJump SelectReturn SelectEntry SelectDriver SelectInv SelectWindows.
From Backend Require Import SelectFamilies SelectIdentity SelectRouting SelectTerms.
From Backend Require RootCut RootEntry RootPhiInput RootAdvance SelectLocalJump SelectLocalPrefix OpenLocated AdapterCases
  SelectPhi SelectPollDemand SelectForwardWindow SelectLocalKeep SelectRuntime RootPaths SelectRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require SelectPollStep SelectPollPath SelectLocalStart.
From Backend Require BufferedPollCompose RootPollWindow BufferedJump BufferedBase BufferedOrigin FixedPublic BufferedSegment Ledger BufferEntry.
Section Jump.
Context (effect : OpenIR.effect) (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (route : routing a) (how : BufferedOrigin.binding) (c : function_call).
Let lo := layout_of md.
Let sites := BufferedBase.support w md os a route.
Let now_at := BufferedBase.current w md os a how ge sites [] c.
Hypothesis Built : force_pieces (module_code_allocated md) = Some os.
Hypothesis Unique : unique_labels (output_lines os) = true.
Hypothesis Honest : SelectRuntime.honest w rt.
Hypothesis Test : BufferedOrigin.buffered c = true.
Theorem row : forall x l pc u inner, site os md x l pc -> reaches route c pc u ->
  SelectPollStep.accepts x = true -> now_at inner l pc u -> OpenLocated.open_reached effect md ge c l ->
  Ledger.account w (call_memory c) (lc_mem l) ->
  run_by route (OutsideStep:=effect) BufferEntry.owned (BufferedBase.result effect w ge) ge lo (cuts os md)
    (BufferedBase.either w md os a how effect ge route c) c false l pc u.
Proof.
  intros x l pc u root Site Machine Check Inv Open Account. pose proof Site as (X & _ & Listed & _).
  unfold SelectPollStep.accepts in Check.
  destruct (action x) as [| | |n eb|] eqn:Act; try discriminate.
  destruct (eb_jump eb) as [p| |] eqn:Jump; try discriminate. destruct p; try discriminate.
  match type of Jump with context [PJump ?j] => destruct j as [[|dst]| | | | |] end; try discriminate.
  apply andb_true_iff in Check as [Check Calls].
  destruct (BufferedJump.jump_start w md os a ge route how c Built x root l pc u n eb (JGoto (Poll dst)) Act Jump I Site Inv)
    as (s & st & locals & cs & xs & m & fuel & b & gs & -> & -> & Neg & Locals & State & Empty & E & Aligned & Here).
  destruct Inv as [Ready Outside Origin Program Path Replay Map Anchor _ _ Roots LocalState ReserveSpace].
  pose proof (FixedPublic.inputs _ _ _ _ (proj1 Program) Ready) as G.
  pose proof (proj1 G) as Member.
  apply BufferedSegment.provider.
  refine (BufferedPollCompose.run effect w md os a ge route how x c root s u (start os x) (eb_label eb) "j" dst st locals cs
    (Exec (eb_label eb) xs (JGoto (Poll dst))) m fuel (BufferedBase.either w md os a how effect ge route c) Test ReserveSpace Program Honest Built Unique X Listed Check _
    (fun which => origin_address md os a Built x which X) Neg Locals ltac:(discriminate)
    (SelectPollPath.jump_path _ _ _ _ _ _ _ _ _ _ _ Empty) Ready Outside Origin Path Replay Machine Map Anchor State Roots LocalState
    (SelectLocalStart.no_declarations _ Empty) _ Open Account _).
  - intros j d. exact (RootPollWindow.poll_window_by os md a ge route Unique Built x n eb b gs dst j d c _ X Listed Act Jump E Aligned Here Calls).
  - exact (RootJump.target md ge c _ _ _ _ _ _ _ _ _ (Poll dst) Program Member Path (or_introl eq_refl)).
  - intros out q y Site0 New Arrived Paid. split; [reflexivity|]. split; [exact Site0|]. left. now exists root.
Qed.
End Jump.
