(** A caller sends an argument packet to a public [[fast-generic-convention|adapter]].
    The private body borrows the stack below that packet. We keep the public heap and account while following the private program counter. *)
From Stdlib Require Import List ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64File
  Amd64Procedure Amd64AuditCompiler Amd64ProcedureLoop Located Gimso SelectRep SelectStack SelectTerms SelectRuntime
  SelectRetained SelectHeap SelectFootprint SelectDriver SelectInv SelectRouting SelectFragment SelectReturn.
From Backend Require BufferedOrigin BufferBody BufferEntry PacketRoot ColdOrigin BufferedEvent RootKind RootCarry
  ProviderDelivery Ledger OpenLocated SelectCall AdapterExit SelectRun PacketTransfer.
From Backend Require BTied FixedSender FixedPublic FixedActivation FixedAnchor SharedExit BufferedFrame BufferedSaved BufferedCut.
Import ListNotations.
Local Open Scope Z_scope.
Definition ready w md c := BufferedOrigin.buffered c = true /\ exists how, FixedSender.ready w md c how.
Lemma cases w md c : ready w md c -> PacketRoot.Generic.ready w md c \/ exists how, FixedActivation.fixed_ready w md c how.
Proof.
  intros [Test [how R]]. destruct (FixedSender.cases _ _ _ _ R) as [[S _]|F]; [|right; now exists how].
  apply ColdOrigin.source_entry in S as [Fast|G]; [pose proof (BufferedEvent.fixed _ _ _ Fast);congruence|now left].
Qed.
Lemma locals w md c : ready w md c -> local_requirements w md c.
Proof.
  intro R. destruct (cases _ _ _ R) as [G|(how & _ & site & xs & (_ & _ & _ & Body & _) & _)];
    [exact (PacketRoot.Generic.initial_locals _ _ _ G)|exact (BufferBody.local _ _ _ Body)].
Qed.
Lemma member w md c : ready w md c -> In (IFunc (call_function c)) md.
Proof.
  intro R. destruct (cases _ _ _ R) as [G|(how & _ & site & xs & (M & _) & _)];
    [exact (proj1 (PacketRoot.Generic.initial_call _ _ _ G))|exact M].
Qed.
Lemma preserve w md c : ready w md c -> preservation w md c.
Proof. intros [_ [h R]]. exact (FixedSender.preservation _ _ _ h R). Qed.
Lemma physical w md c : ready w md c -> preservation w md (PacketTransfer.physical c).
Proof. intro R. destruct (preserve _ _ _ R). constructor; assumption. Qed.
Lemma limits w md c : let s := call_machine c in ready w md c ->
  0 <= limit s - stack_slack /\ (tls s + 24 <= limit s - stack_slack \/ stack s + 8 <= tls s) /\
  (forall x, limit s - stack_slack <= x < stack s + 8 \/ tls s <= x < tls s + 24 -> mapped s x = true) /\
  origin_tables w md s /\ inline_space c /\ stack s + 8 <= size_modulus S64.
Proof. intros s [T [h R]]. exact (FixedPublic.limits _ _ _ h R T). Qed.
Lemma callers w md c : ready w md c -> exists K, caller_roots w K (call_machine c) (call_memory c).
Proof.
  intro R. destruct (cases _ _ _ R) as [G|(h & _ & site & xs & Entry & _)].
  - destruct (PacketRoot.Generic.initial_call _ _ _ G) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & args & pl & rc & K & ro & _ & _ & _ & _ & _ & _ & _ & Roots & _). now exists K.
  - destruct Entry as (_ & _ & _ & _ & _ & _ & _ & _ & _ & words & K & ro & fr & _ & _ & _ & _ & _ & Roots & _). now exists K.
Qed.
Definition root c b := let s := call_machine c in let t := call_machine b in
  stack t < stack s /\ limit s - stack_slack + 8 <= stack t /\ tls t = tls s /\ limit t = limit s /\
  top_link s t = top_link s s /\ borrowed c b.
Record setup w md c b : Prop := {
  public : ready w md c;
  private_root : root c b;
  loan : FixedSender.backed c (call_machine b);
  prior : surviving (call_machine c) (call_machine b);
  tables : metadata_kept w (call_machine c) (call_machine b);
  linked : callers_linked w (call_machine c) (call_machine b) (call_machine b)
}.
Section Body.
Context (w : world) (md : Syntax.module) (os : list (list (list line))) {rt : linkage} (a : addresses rt (output_lines os)).
Definition support (mode : routing a) o := sites_for_by (service_prefix mode w o)
  (match mode with FileRun _ _ => fun x => line_at a x = None | ImageRun _ _ away _ _ _ => away end)
  w md (BufferedOrigin.lender o) a.
Context (how : BufferedOrigin.binding).
Definition anchor := BufferedFrame.anchor w md os a (FixedAnchor.tail w md os a how).
Definition current ge := BufferedCut.current w md os a ge (FixedAnchor.tail w md os a how) how true.
Lemma start c b u : BufferedOrigin.buffered c = true -> FixedSender.ready w md c how -> anchor c b u -> setup w md c b.
Proof.
  intros Test R A. destruct (BufferedFrame.shape _ _ _ _ _ _ _ _ A) as (Lo & Low & TLS & Lim & Top & Bor & _).
  assert (Shape : root c b) by (exact (conj Lo (conj Low (conj TLS (conj Lim (conj Top Bor)))))).
  assert (Public : ready w md c) by (split; [exact Test|now exists how]).
  unfold anchor,BufferedFrame.anchor,RootKind.anchor in A. destruct (PacketRoot.adapter c) eqn:P.
  - destruct A as (pl & i & pc & _ & _ & _ & _ & _ & _ & _ & _ & Map & Prior & Meta & Linked & _).
    constructor; try assumption. unfold FixedSender.backed,ImageOrigin.backed in *. intros x X. apply Map.
    unfold BufferedOrigin.lent in X. rewrite Test in X. unfold ImageOrigin.lent. rewrite P.
    exact (proj2 (PacketTransfer.physical_loan _ _ P) X).
  - destruct A as [(_ & _ & _ & _ & _ & _ & Map & Prior & Meta & Linked) _]. constructor; assumption.
Qed.
Lemma lookup c b u : anchor c b u -> exists pc, caller_pc (call_machine b) = address_of a pc /\ line_at a (address_of a pc) = Some pc.
Proof.
  unfold anchor,BufferedFrame.anchor. destruct (PacketRoot.adapter c) eqn:P.
  - exact (RootCarry.lookup _ _ _ _ _ _ P u).
  - intros [(_ & (tag & need & ws & res & pc & _ & _ & PC & Line & _) & _) _]. now exists pc.
Qed.
Lemma carry c b u v : BufferedOrigin.buffered c = true -> FixedSender.ready w md c how -> anchor c b u ->
  clos_refl_trans _ (BufferedSaved.write w md c b) u v -> anchor c b v.
Proof.
  intros T R A Steps. apply (BufferedFrame.carry _ _ _ _ _ _ _ _ _ A).
  eapply BufferedSaved.across; [exact T|exact R|exact A|exact Steps|].
  exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (BufferedFrame.shape _ _ _ _ _ _ _ _ A))))))).
Qed.
Definition state E ge m c skip l p u := exists inner, current ge (support m) skip c inner l p u /\
  OpenLocated.open_reached E md ge c l /\ Ledger.account w (call_memory c) (lc_mem l).
Definition either E ge m c d l p u := d = c /\ (exists x, site os md x l p) /\
  (state E ge m c [] l p u \/ exists dest, state E ge m c [dest] l p u).
End Body.
Definition result E w ge c why v o mem := if FixedActivation.fixed_buffer c then
  match why with
  | Returned k => BTied.returned E w ge c k v o mem
  | AccessFailure => FileCall.result (function_lower w) c AccessFailure v o mem
  | StackOverflow => True end else ProviderDelivery.result E w ge c why v o mem.
Definition checked E w ge c why v o mem := match why with
  | AccessFailure => SelectRep.result AccessFailure v o mem
  | _ => result E w ge c why v o mem end.
Lemma local E w ge : SelectCall.local_exit (checked E w ge).
Proof.
  split; [|intros;assumption]. intros c j v o m. cbn [checked]. unfold result.
  destruct (FixedActivation.fixed_buffer c); [|exact (proj1 (AdapterExit.local E w ge) c j v o m)].
  intro R. destruct (SharedExit.post _ _ _ _ _ _ _ _ R) as [t Pair]. revert Pair.
  intros [[(fr & fuel & ir & K & ro & arrays & _ & _ & _ & _ & _ & _ & _ & _ & Eq & _) _] _]. exact Eq.
Qed.
