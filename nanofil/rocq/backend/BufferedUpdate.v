(** A store changes heap bytes but leaves the allocation table alone.
    The public call can therefore reuse its space budget while the
    private [[frame]] advances to the next instruction. *)
From Backend Require BufferedBase BufferedFrame FixedSender.
From Backend Require BufferedOrigin.
From Stdlib Require Import List ZArith Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64AuditCompiler Amd64File
  Amd64ProcedureLoop Located LocatedAllocation Gimso SelectRep SelectDriver SelectRetained
  SelectRuntime SelectRouting SelectInv SelectLiveness SelectWindows.
From Backend Require RootSaved RootCarry RootEntry RootCut OpenLocated Ledger History AdapterCases.
Import ListNotations.

Lemma advance {how : BufferedOrigin.binding} E w md os {rt} (a : addresses rt (output_lines os)) ge mode c inner l pc u next j v s results :
  BufferedOrigin.buffered c = true ->
  BufferedBase.current w md os a how ge (BufferedBase.support w md os a mode) [] c inner l pc u ->
  OpenLocated.open_reached E md ge c l -> Ledger.account w (call_memory c) (lc_mem l) ->
  local_path ge (layout_of md) results l next ->
  lf_locals (lc_frame next) = lf_locals (lc_frame l) ->
  FixedSender.backed c v -> BufferedFrame.intact c inner v ->
  active_frame w md os a inner s next v -> resident w md c next v -> SelectLocalState.live w md c next v ->
  frame_ready next -> item_start os md j -> (exists x, SelectDriver.site os md x next j) ->
  BufferedBase.either w md os a how E ge mode c c next j v.
Proof.
  intros Test Now Open Paid Steps Locals Back Saved State Roots Live Frame Begin Site.
  destruct Now as [Ready Outside Origin Program Path Replay _ Anchor _ _ _ _ Bank].
  pose proof (BufferedBase.start w md os a how c inner u Test Ready Anchor) as Setup.
  pose proof (BufferedBase.member _ _ _ (BufferedBase.public _ _ _ _ Setup)) as M.
  destruct (RootEntry.paths _ _ _ _ _ _ _ Program M Steps Path Replay Open) as (Later & Again & Arrived).
  assert (Kept : lc_callers next = lc_callers l /\ m_regions (lc_mem next) = m_regions (lc_mem l)).
  { clear -Steps. induction Steps as [p q (_ & Callers & Regions & _)|p|p q r _ A _ B]; intuition congruence. }
  destruct Kept as [Callers Regions].
  split; [reflexivity|]. split; [exact Site|]. left. exists inner. split.
  - constructor; try assumption.
    + exact (BufferedFrame.carry _ _ _ _ _ _ _ _ _ Anchor Saved).
    + auto.
    + left. split; [exact Begin|]. apply running; [exact Frame|now exists s|exact Begin].
    + unfold balance in *. rewrite Locals,Callers. exact (SelectBank.change _ _ _ _ _ Bank Regions).
  - split; [exact Arrived|]. eapply Ledger.advance; [exact Paid|now apply History.same].
Qed.
