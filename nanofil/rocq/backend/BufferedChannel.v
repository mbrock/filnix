(** A result move runs in the adapter's private [[frame]]. When the
    move finishes, the public caller must still find its saved registers
    and the return address where it left them. *)
From Backend Require OpenIR OpenLocated SelectRun SelectLocalState SelectRetained SelectRuntime Ledger
  BufferEntry BufferedFrame BufferedBase BufferedOrigin FixedSender BufferedSegment RootPosition.
From Stdlib Require Import String List Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Memory Amd64Word Amd64Machine Amd64Flow Amd64ProcedureLoop
  Amd64AuditCompiler Amd64Compiled Amd64File Located Gimso SelectLayout SelectFile SelectRep SelectFragment
  SelectEntry SelectCall SelectDriver SelectStack SelectReturn SelectMoves SelectReservation SelectRelease
  SelectAdapterFrame SelectRouting Amd64Procedure Amd64LoopGuard SelectInv.
Import ListNotations.
Local Open Scope nat_scope.
Section File.
Context (how : BufferedOrigin.binding).
Context (E : OpenIR.effect) (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (m : routing a) (c : function_call).
Let sites := BufferedBase.support w md os a m.
Let lo := layout_of md.
Let cut := cuts os md.
Let rep := BufferedBase.either w md os a how E ge m c.
(** The result moves reach another instruction without returning from
    the function. This lets us lift them without comparing exit values. *)
Definition no_return : FileCall.exit_contract := fun _ _ _ _ _ => False.
Let result := no_return.
Let run := run_by m (OutsideStep:=E) BufferEntry.owned result ge lo cut rep c.
Variable test : BufferedOrigin.buffered c = true.

(** The next instruction either follows the moves or sits at the target
    of a single jump. Both paths restore the same public caller. *)
Lemma channel l last v : channel_exit md os (lc_frame l) (lc_callers l) last ->
  (forall j, item_start os md j -> BufferedBase.state w md os a how E ge m c [] l j v) ->
  run (cut last) l last v.
Proof.
  intros [([Cut Start] & Site)|(name & dst & At & Open & Label & [Cut Start] & Site)] Restore.
  - unfold cut. rewrite Cut. apply as_tree,SelectRun.leaf. split; [reflexivity|].
    split; [destruct l as [[] cs mem fuel]; apply Site|left;now apply Restore].
  - unfold cut. rewrite Open. eapply routed_line; [exact At|apply ordinary_here; discriminate| |].
    + exists (Basic (Amd64AuditDecode.Jump None name)). split; [reflexivity|].
      intros addr size need Touch. rewrite file_attempted_basic in Touch. discriminate.
    + intro h. assert (GoTo : file_step a h last (ins0 "jmp"%string [sym name]) v = Some (Go dst,v)).
      { change (option_map (fun k => (Go k,v)) (label_pc (output_lines os) name) = Some (Go dst,v)). now rewrite Label. }
      unfold ins0 in GoTo. rewrite GoTo. exists l. split; [apply rt_refl|]. unfold cut. rewrite Cut. apply as_tree,SelectRun.leaf.
      split; [reflexivity|]. split; [destruct l as [[] cs mem fuel]; apply Site|left;now apply Restore].
Qed.

(** The last store changes only private bytes. The restored roots now
    include any destination that the caller skipped during the moves. *)
Lemma restore skip inner l p u s v last : BufferedBase.current w md os a how ge sites skip c inner l p u ->
  OpenLocated.open_reached E md ge c l -> Ledger.account w (call_memory c) (lc_mem l) ->
  frame_ready l -> active_frame w md os a inner s l v -> local_bytes s u v -> mapped v = mapped u ->
  SelectRetained.resident w md c l v -> SelectLocalState.live w md c l v ->
  channel_exit md os (lc_frame l) (lc_callers l) last -> run (cut last) l last v.
Proof.
  intros [Ready External Origin Program Path Replay Map Anchor _ _ _ _ Bank] Actual Account Frame State Local Same Roots Live Exit.
  apply channel; [exact Exit|]. intros j Start. exists inner. split; [|now split]. constructor; try assumption.
  - unfold FixedSender.backed. now rewrite Same.
  - exact (proj2 (BufferedFrame.frame _ _ _ _ _ _ _ _ _ Anchor (bounds_at _ _ _ _ _ _ _ _ State)) v Local).
  - intros _. exact Frame.
  - left. split; [exact Start|apply running; eauto].
Qed.

(** We follow the private instructions up to the next cut. Since none
    can return, the public run can use its own return contract. *)
Lemma finish inner l pc u lines post :
  BufferedBase.anchor w md os a how c inner u -> FixedSender.ready w md c how ->
  lines <> [] -> stays_on m lines -> placed_at (output_lines os) pc lines ->
  (forall j, pc < j < pc + List.length lines -> cut j = false) ->
  fragment result a inner ge lo post lines pc l u ->
  (forall dst next v j, post dst next v -> destination (output_lines os) (pc + List.length lines) dst j ->
    run (cut j) next j v) ->
  run_by m (OutsideStep:=E) BufferEntry.owned (BufferedBase.result E w ge) ge lo cut rep c false l pc u.
Proof.
  intros Base Ready Nonempty Stay At Quiet Frag Next.
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ test Ready Base) as Setup.
  destruct (BufferedBase.lookup _ _ _ _ how _ _ _ Base) as (apc & Addr & Lookup).
  assert (Word : line_at a (caller_pc (call_machine inner)) = Some apc) by now rewrite Addr.
  pose proof (BufferedBase.private_root _ _ _ _ Setup) as Root.
  assert (Run : run false l pc u).
  { eapply RootPosition.segment; [exact Nonempty|exact At|exact Stay|exact Quiet| |exact Next].
    exact (BufferedSegment.adapter_fragment (result:=result) ltac:(split; intros; contradiction) c inner a ge lo _ _ _ _ _ apc Root Word Frag). }
  apply as_tree in Run. apply as_tree. eapply SelectRun.carry_path with (root:=l); [| | |exact Run|apply rt_refl].
  - auto.
  - auto.
  - contradiction.
Qed.
End File.
