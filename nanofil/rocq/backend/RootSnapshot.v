(** A variadic body reads the [[snapshot]] through its private frame.
    The public caller still owns the borrowed stack. We use the same
    address calculation as a fixed call and preserve the adapter's
    return address across the result stores. *)

From Stdlib Require Import List String ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Backend Require Import SelectRouting SelectLetRoute SelectAccessSetup Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64File Amd64AllocatedHome Located LocatedAllocation
  SelectRep SelectFile Gimso EmitInst SelectRetained SelectFragment Emit Amd64Compiled
  Amd64StaticUsesLines Amd64EmitListing SelectLayout SelectDriver Amd64AuditCompiler Amd64AuditEffect
  Amd64Survives SelectMoves SelectLoadForm SelectRoutes SelectWindows SelectLoad SelectLet SelectCompare
  SelectInv LocatedNeed SelectTyped SelectTerms SelectAllocForm SelectLiveness SelectPointerFrame
  SelectSpill SelectFlightInputs SelectALU SelectExternal SelectCursorForm SelectCursorSite SelectCursorResult
  SelectCursorMoves SelectCursorStep SelectRootedReload SelectPointerDemand.
From Backend Require SelectRuntime SelectPollPath SelectPair SelectForwardKeep LocatedLive.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

From Backend Require Import SelectSnapshot.
From Backend Require RootPaths RootWindow ProviderLoan ProviderRoot PacketTransfer RootCut RootPosition
  PacketRoot ImageOrigin OpenLocated Ledger BufferEntry ColdOrigin.
Section CallerMode.
Context {allow_locals : bool}.

Section File.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv).
Let lo := layout_of md.

Theorem snapshot_run_by (mode : routing a) {result : FileCall.exit_contract} c inner test sites x l pc u :
  let rep := RootPaths.restrict (RootPosition.body OutsideStep w md os a ge c test allow_locals sites []) in
  SelectRuntime.honest w rt -> force_pieces (module_code_allocated md) = Some os ->
  fam_snapshot x = true -> site os md x l pc -> RootPaths.executing l -> RootCut.current w md os a ge allow_locals sites [] c inner l pc u ->
  OpenLocated.open_reached OutsideStep md ge c l -> Ledger.account w (call_memory c) (lc_mem l) ->
  run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo (cuts os md) rep c false l pc u.
Proof.
  intros rep Honest Built Ok Site Stack Inv Path0 Account.
  destruct (snapshot_shape _ Ok) as (ord & eb & pos & idx & off & d & Act & Source & Dest & No).
  refine (RootWindow.window_at w md os a ge mode c inner test sites x l pc u _ _ _ _ _ (Let d P VaArgs [Const off]) Built Act eq_refl No Site Stack Inv Path0 Account _).
  intros s st locals cs b lead trail rest j m fuel Eq Lead Trail Control Frame Here Open Stop Exit. subst l.
  destruct Inv as [[Ready _ _] Outside Origin Program Path Replay Map Anchor _ Phase Roots Locals _].
  unfold ImageOrigin.source in Ready. rewrite test in Ready.
  destruct (RootPaths.frame _ _ _ _ _ _ _ _ test Anchor (bounds_at _ _ _ _ _ _ _ _ Frame)) as (Private & Bound & Saved).
  pose proof (ProviderRoot.below _ _ Private) as Low.
  destruct Private as (_ & (_ & _ & _ & _ & TLS & Limit & Head & _) & _).
  destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as
    (Parent & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & args & pl & rc & K & ro & _ & _ & _ & _ &
      (_ & Apart & _) & _ & _ & _ & (_ & _ & _ & Ptr & Canon) & _).
  assert (Inputs : inputs_ok md c).
  { exact (conj Parent (conj (PacketRoot.Generic.initial_bytes _ _ _ Ready) (conj Ptr Canon))). }
  pose proof (ColdOrigin.source_preservation w md c (proj2 (ColdOrigin.source_entry _ _ _) (or_intror Ready))) as Preserve.
  refine (ProviderLoan.transfer a mode OutsideStep result ge lo c (cuts os md) rep (cuts os md) (fun _ H => H) false _ pc u _).
  refine (snapshot_body (allow_locals:=allow_locals) w md os a ge (ProviderLoan.restricted a mode) _ c (PacketTransfer.physical c) inner
    x pc u ord eb pos idx off d s st locals cs b lead trail rest j m fuel Honest Program Inputs Preserve
    (Z.lt_le_incl _ _ Low) TLS Head Bound Bound _ (proj1 Site) Act Source Dest Path Roots Locals Lead Trail Frame Here Open _).
  - destruct (suspended_at _ _ _ _ _ _ _ _ Frame) as (ls & Chain & _).
    destruct (SelectStack.chain_bounds _ _ _ _ _ _ Chain) as (High & Lim & Thread).
    change (tls (call_machine c) + 24 <= limit (call_machine c) - stack_slack \/ stack (call_machine c) + 8 <= tls (call_machine c)) in Apart. lia.
  - intros out v last More After M Local Live Resident. rewrite Stop. apply as_tree,SelectRun.leaf. unfold ProviderLoan.next.
    refine (Exit out v More After _ (Saved v Local) Live Resident). unfold ImageOrigin.backed. now rewrite M.
Qed.
End File.
End CallerMode.
