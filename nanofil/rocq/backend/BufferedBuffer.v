(** A nested adapter uses the same result buffer as the public entry.
    The buffer must miss both the private stack and every older link
    that the collector can follow. *)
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

(** The private stack ends below the public stack, away from the buffer. *)
Lemma space : inline_space root.
Proof.
  pose proof (BufferedBase.private_root _ _ _ _ Ready) as Pair.
  pose proof (proj1 Pair) as Below.
  destruct Pair as (_ & _ & T & Lim & _).
  destruct (proj1 (proj2 (proj2 (proj2 (proj2 (BufferedBase.limits _ _ _ (BufferedBase.public _ _ _ _ Ready))))))) as [Limit Pages].
  unfold inline_space,cc. rewrite T,Lim. split; [exact Limit|]. intros i X.
  destruct (Pages i X) as [Page Apart]. split; [|lia].
  rewrite (BufferedBase.loan _ _ _ _ Ready i); [exact Page|unfold BufferedOrigin.lent; rewrite (proj1 (BufferedBase.public _ _ _ _ Ready)); right; now right].
Qed.

(** The public loan maps every word of the smaller private stack. *)
Lemma word v p : backed root v -> limit outer - stack_slack <= p -> p <= stack outer -> accessible S64 p v = true.
Proof.
  intros Map Low High. apply all_mapped_spec. intros i I. change (0 <= i < 8) in I.
  assert (Inside : SelectRep.lent root (p+i)) by (apply SelectPoll.lent_stack; fold outer; lia).
  rewrite Map by assumption. rewrite (BufferedBase.loan _ _ _ _ Ready _ (BufferedPins.subloan _ _ _ _ Ready _ Inside)).
  pose proof (proj1 (BufferedBase.private_root _ _ _ _ Ready)).
  destruct (BufferedBase.private_root _ _ _ _ Ready) as (_ & _ & _ & Lim & _).
  apply (proj1 (proj2 (proj2 (BufferedBase.limits _ _ _ (BufferedBase.public _ _ _ _ Ready))))). left. unfold outer in *. lia.
Qed.

(** A link above the private stack already belonged to the public
    caller. The entry contract keeps those links outside the buffer. *)
Lemma links s u v : surviving (call_machine c) outer ->
  callers_linked w outer s u -> private_change outer u v ->
  limit outer - stack_slack <= stack s + 8 ->
  (forall x, (x < tls s+16 \/ tls s+24 <= x) -> ~ cc outer x -> bytes v x = bytes u x) ->
  callers_linked w outer s v.
Proof.
  intros Saved Old Private Low Same.
  pose proof (BufferedBase.public _ _ _ _ Ready) as G.
  pose proof (BufferedBase.private_root _ _ _ _ Ready) as Pair.
  refine (keep_nodes_metadata w root s u v _ Old _).
  - exact (private_metadata_by _ _ _ _ _ (BufferedBase.preserve _ _ _ G) (BufferedLoan.private _ _ _ _ Pair Private)).
  - intros p o x Node X. destruct (Old _ _ Node) as (Hi & Sep & _ & Where & _).
    apply Same; [lia|]. destruct Where as [Inside|Outside].
    + intro In. exact (proj2 (proj2 space x In) ltac:(unfold outer in *; lia)).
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

(** The result buffer may change between unlinking the callee and
    reading the result. Neither the saved words nor auxiliary arrays
    occupy that buffer. *)
Lemma slots K m s u v : stack s <= stack outer ->
  SelectMapLocal.return_map w K m (call_machine c) s u ->
  mapped v = mapped u ->
  (forall x, (x < tls s+16 \/ tls s+24 <= x) -> ~ cc outer x -> bytes v x = bytes u x) ->
  top_link (call_machine c) v = top_link s s -> metadata_kept w u v ->
  SelectMap.mapped_slots w (call_machine c) K m v.
Proof.
  intros Low (Pages & TLS & Words & Arrays) Same Agree Head Meta.
  pose proof (proj1 (BufferedBase.private_root _ _ _ _ Ready)) as Below.
  destruct (BufferedBase.private_root _ _ _ _ Ready) as (_ & _ & Thread & _).
  unfold outer in *. split; [unfold SelectMap.outer_mapped; now rewrite Same|]. rewrite Head. split.
  - eapply SelectMapLocal.saved_map; [exact Words|exact Meta|]. intros p _ Away Buffer.
    apply Agree; [exact Away|]. unfold cc in *. now rewrite Thread,<- TLS.
  - eapply SelectMapLocal.private_aux with (low:=stack s+8); [lia|rewrite <- TLS; exact (proj1 Words)|exact Arrays|exact Meta|exact Same|].
    intros p _ Away Buffer. apply Agree; [now rewrite TLS|]. unfold cc. now rewrite Thread.
Qed.
End Buffer.
