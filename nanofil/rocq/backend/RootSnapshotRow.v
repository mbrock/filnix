(** Reading a [[snapshot]] can happen below a suspended caller.
    The cursor operation leaves that caller in place and preserves
    the adapter’s saved stack while it installs the new pointer. *)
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
From Backend Require RootPaths ProviderLoan ProviderRoot PacketTransfer RootCut RootPosition
  PacketRoot ImageOrigin ColdOrigin.
Section File.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv).
Let lo := layout_of md.
From Backend Require AdapterCases.
From Backend Require RootUpdate.
Theorem row (mode : routing a) c : PacketRoot.adapter c = true -> SelectRuntime.honest w rt ->
  force_pieces (module_code_allocated md) = Some os ->
  AdapterCases.handles OutsideStep w md os a ge mode c [] (fun x _ => fam_snapshot x = true).
Proof.
  intros test Honest Built x l pc u inner Site Cut0 Machine Ok Inv Path0 Account.
  set (rep := AdapterCases.either OutsideStep w md os a ge mode c).
  destruct (snapshot_shape _ Ok) as (ord & eb & pos & idx & off & d & Act & Source & Dest & No).
  pose proof Inv as [_ _ _ _ _ _ _ _ _ Phase _ _ _].
  destruct Phase as [[_ Phase]|[Suffix _]].
  2: { destruct Site as (X & _ & _ & Match). unfold matches in Match. rewrite Act in Match.
       destruct (lf_at _) as [|name [pred|]|]; try contradiction.
       destruct Match as [[-> _]|[Resume _]]; [now elim (SelectFamilies.fresh_cut md os Built x X)|].
       assert (Empty : resumes os md x = []).
       { apply no_resumes. apply Forall_forall. intros line InL. apply forallb_forall with (x:=line) in No; [|exact InL].
         exact (uninterrupted_outside _ _ _ (fun name => runtime_external _ _ name Built) No). }
       rewrite Empty in Resume. contradiction. }
  refine (SelectCursorSite.cursor_window w md os a x inner l pc u ord eb pos idx _ (Let d P VaArgs [Const off]) _ Built Act eq_refl No Site Phase _).
  intros s st locals cs b lead trail rest j m fuel Eq Lead Trail Control Frame Here Open [Stop Begin] Next. subst l.
  pose proof Inv as [[Ready _ _] Outside Origin Program Path Replay Map Anchor _ _ Roots Locals _].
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
  refine (ProviderLoan.transfer a mode OutsideStep (ProviderDelivery.result OutsideStep w ge) ge lo c (cuts os md) rep (cuts os md) (fun _ H => H) false _ pc u _).
  refine (snapshot_body (allow_locals:=true) w md os a ge (ProviderLoan.restricted a mode) _ c (PacketTransfer.physical c) inner
    x pc u ord eb pos idx off d s st locals cs b lead trail rest j m fuel Honest Program Inputs Preserve
    (Z.lt_le_incl _ _ Low) TLS Head Bound Bound _ (proj1 Site) Act Source Dest Path Roots Locals Lead Trail Frame Here Open _).
  - destruct (suspended_at _ _ _ _ _ _ _ _ Frame) as (ls & Chain & _).
    destruct (SelectStack.chain_bounds _ _ _ _ _ _ Chain) as (High & Lim & Thread).
    change (tls (call_machine c) + 24 <= limit (call_machine c) - stack_slack \/ stack (call_machine c) + 8 <= tls (call_machine c)) in Apart. lia.
  - intros out v last More After M Local Live Resident. rewrite Stop. apply as_tree,SelectRun.leaf. unfold ProviderLoan.next.
    rewrite Stop. apply as_tree,SelectRun.leaf.
    destruct (Next out m) as [AfterFrame Later].
    eapply RootUpdate.advance; [exact test|exact Inv|exact Path0|exact Account|exact More|reflexivity| | |exact After|exact Resident|exact Live|exact AfterFrame|exact Begin|exact Later].
    + unfold PacketRoot.backed. rewrite M. unfold ImageOrigin.backed,ImageOrigin.lent in Map. now rewrite test in Map.
    + pose proof (Saved v Local) as New. unfold RootKind.anchor in New. rewrite test in New.
      destruct New as (? & ? & ? & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Keep). exact Keep.
Qed.
End File.
