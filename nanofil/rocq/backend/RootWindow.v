(** Computing a cursor into the [[snapshot]] changes no heap objects.
    The next instruction inherits the same allocation budget and
    the same return address in the adapter. *)

From Stdlib Require Import List String ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Backend Require SelectForwardKeep.
From Backend Require Import Asm Plan Layout Regs Fuse Amd64Word Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64File Amd64AllocatedHome Located LocatedAllocation
  SelectRep SelectFile Gimso EmitInst SelectRetained SelectFragment Emit Amd64Compiled
  Amd64StaticUsesLines Amd64EmitListing SelectLayout SelectDriver Amd64AuditCompiler Amd64AuditEffect
  Amd64Survives SelectMoves SelectLoadForm SelectRoutes SelectWindows SelectLoad SelectLet SelectCompare
  SelectInv LocatedNeed SelectTyped SelectTerms SelectAllocForm SelectLiveness SelectPointerFrame
  SelectSpill SelectFlightInputs SelectALU SelectExternal SelectCursorForm SelectRouting.
From Backend Require SelectRuntime SelectFamilies.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section CallerMode.
Context {allow_locals : bool}.

Section File.
Context {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (mode : routing a).
Let lo := layout_of md.
From Backend Require SelectCursorSite RootEntry RootPaths RootPosition RootCut RootKind ImageOrigin OpenLocated Ledger BufferEntry PacketRoot.
Context (c inner : function_call) (test : PacketRoot.adapter c = true) (sites : function_call -> Prop).
Let rel := RootPaths.restrict (RootPosition.body OutsideStep w md os a ge c test allow_locals sites []).
Let run := run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo (cuts os md) rel c.

Lemma window_at x l pc u ord eb off idx actions i :
  force_pieces (module_code_allocated md) = Some os ->
  action x = Instruction ord eb off (EPlain idx (PAbi actions)) -> cursor_op actions = Some i ->
  forallb (uninterrupted runtime_name) (emitted x) = true ->
  site os md x l pc -> RootPaths.executing l -> RootCut.current w md os a ge allow_locals sites [] c inner l pc u ->
  OpenLocated.open_reached OutsideStep md ge c l -> Ledger.account w (call_memory c) (lc_mem l) ->
  (forall s st locals cs b lead trail rest j m fuel,
    l = cursor (fn x) st locals cs b (lead ++ i :: trail ++ rest) j m fuel ->
    prepared_insts lead = [] -> prepared_insts trail = [] ->
    frame_ready l -> active_frame w md os a inner s l u ->
    placed_at (output_lines os) pc (emitted x) ->
    (forall h, (pc < h < pc + List.length (emitted x))%nat -> cuts os md h = false) ->
    cuts os md (pc + List.length (emitted x))%nat = true ->
    (forall out v, let last := cursor (fn x) out locals cs b rest j m fuel in
      local_path ge lo (map fst (Validate.inst_temp_defs i)) l last -> active_frame w md os a inner s last v ->
      ImageOrigin.backed c v -> RootKind.anchor w md os a c inner v ->
      SelectLocalState.live w md c last v -> resident w md c last v -> run (cuts os md (pc + List.length (emitted x))%nat)
        last (pc + List.length (emitted x))%nat v) -> run false l pc u) -> run false l pc u.
Proof.
  intros Built Act Op No Site [Stack _] Inv Reach Account Body.
  pose proof Inv as [Ready Outside Origin Program Path Replay Map Anchor _ Phase Roots _ Reserved].
  destruct Phase as [[_ Phase]|[Suffix _]].
  2: { destruct Site as (X & _ & _ & Match). unfold matches in Match. rewrite Act in Match.
       destruct (lf_at _) as [|name [pred|]|]; try contradiction.
       destruct Match as [[-> _]|[Resume _]]; [now elim (SelectFamilies.fresh_cut md os Built x X)|].
       assert (Empty : resumes os md x = []).
       { apply no_resumes. apply Forall_forall. intros line InL. apply forallb_forall with (x:=line) in No; [|exact InL].
         exact (uninterrupted_outside _ _ _ (fun name => runtime_external _ _ name Built) No). }
       rewrite Empty in Resume. contradiction. }
  refine (SelectCursorSite.cursor_window w md os a x inner l pc u ord eb off idx actions i _ Built Act Op No Site Phase _).
  intros entry st locals cs b lead trail rest j m fuel Eq Lead Trail Control Active Placed Open [Cut Begin] Site'.
  subst l. refine (Body entry st locals cs b lead trail rest j m fuel eq_refl Lead Trail Control Active Placed Open Cut _).
    + intros out v last Steps Frame Back Saved Alive Resident. rewrite Cut. apply as_tree. apply SelectRun.leaf.
      split; [split; [exact Stack|exact I]|]. split; [reflexivity|]. split; [exact (proj2 (Site' out m))|].
      pose proof (ImageOrigin.initial _ _ _ Ready) as Start0. unfold ImageOrigin.source in Start0. rewrite test in Start0.
      destruct (RootEntry.paths _ _ _ _ _ _ _ Program (proj1 (PacketRoot.Generic.initial_call _ _ _ Start0)) Steps Path Replay Reach) as (Path' & Replay' & Reach').
      exists inner. split; [left|now split].
      pose proof (proj1 (Site' out m)) as Ready'.
      constructor; try assumption.
      * intros; exact Ready'.
      * left. split; [exact Begin|apply running; [exact Ready'|now exists entry|exact Begin]].
Qed.
End File.
End CallerMode.
