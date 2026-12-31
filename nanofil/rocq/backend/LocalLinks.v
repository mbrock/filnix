(** A nested adapter uses the same result buffer as the public entry.
    The buffer must miss both the private stack and every older link
    that the collector can follow. *)
From Backend Require BufferedBuffer.
From Backend Require BufferedInvoke BufferedEntryFunction BufferedLoan BufferedPins BufferedLet BufferedScan BufferedBase BufferedSegment BufferedAdvance FixedSender FixedAnchor BufferedFrame BufferedCut BufferedSaved.
From Backend Require BufferedOrigin.
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Semantics.
From Backend Require Import Asm Amd64Step Amd64Word Amd64Machine Amd64Memory Amd64Flow Amd64File Amd64ProcedureLoop
  Amd64AuditCompiler Located Gimso SelectRep SelectStack SelectInv SelectRuntime SelectRetained.
From Backend Require RootSaved ProviderRoot PacketRoot RootInstall ColdOrigin RootKind SelectPoll SelectMap SelectMapLocal.
Local Open Scope Z_scope.
Section Buffer.
Context (w : world) (md : Syntax.module) (c root : function_call) (Ready : BufferedBase.setup w md c root).
Let outer := call_machine root.
Lemma links s u v : surviving (call_machine c) outer ->
  callers_linked w outer s u -> private_change outer u v ->
  limit outer - stack_slack <= stack s + 8 ->
  (forall x, stack s <= x -> (x < tls s+16 \/ tls s+24 <= x) -> ~ cc outer x -> bytes v x = bytes u x) ->
  callers_linked w outer s v.
Proof.
  intros Saved Old Private Low Same.
  pose proof (BufferedBase.public _ _ _ _ Ready) as G.
  pose proof (BufferedBase.private_root _ _ _ _ Ready) as Pair.
  refine (keep_nodes_metadata w root s u v _ Old _).
  - exact (private_metadata_by _ _ _ _ _ (BufferedBase.preserve _ _ _ G) (BufferedLoan.private _ _ _ _ Pair Private)).
  - intros p o x Node X. destruct (Old _ _ Node) as (Hi & Sep & _ & Where & _).
    apply Same; [lia|lia|]. destruct Where as [Inside|Outside].
    + intro In. exact (proj2 (proj2 (BufferedBuffer.space _ _ _ _ Ready) x In) ltac:(unfold outer in *; lia)).
    + destruct Pair as (_ & _ & TLS & _ & Top & _).
      destruct (BufferedBase.callers _ _ _ G) as (K & _ & Links & _).
      assert (Eq : top outer = top (call_machine c)).
      { change (top_link (call_machine root) (call_machine root) = top_link (call_machine c) (call_machine c)). unfold top_link. rewrite TLS. exact Top. }
      unfold linked_frame,saved_origin in Outside. rewrite Eq in Outside.
      assert (NZ : top (call_machine c) <> 0) by (clear -Outside; induction Outside; assumption).
      rewrite (proj2 (Z.eqb_neq _ _) NZ) in Outside.
      destruct (Links p o (RootInstall.reverse _ _ Saved _ _ Outside)) as (_ & _ & _ & _ & _ & _ & [[_ Away] _] & _).
      unfold cc,outer. rewrite TLS. exact (Away x X).
Qed.
End Buffer.
