(** A fixed [[fast-generic-convention|adapter]] puts its saved register and two return addresses above the private [[frame]].
    We bound the private stack by the public loan so a body step cannot overwrite those words. *)
From Stdlib Require Import List ZArith Lia Relations.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64File
  Amd64Procedure Amd64AuditCompiler Located Gimso SelectRep SelectStack SelectTerms SelectRuntime
  SelectRetained SelectHeap SelectFootprint SelectDriver SelectInv SelectRouting SelectFragment.
From Backend Require SelectCrossStack PacketRoot PacketTransfer SelectHomes BufferedOrigin RootKind RootPaths.
From Backend Require FixedSender FixedActivation FixedPublic.
Local Open Scope Z_scope.
Section Entry.
Context (w : world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (tail : function_call -> function_call -> Prop)
  (how : BufferedOrigin.binding) (c b : function_call).
Let s := call_machine c.
Let t := call_machine b.
Definition window x := stack t <= x < stack s + 8.
Definition intact u := forall x, window x -> bytes u x = bytes t x.
Definition anchor u := if PacketRoot.adapter c then RootKind.anchor w md os a c b u else
  tail c b /\ stack t + 16 + stack_bytes (SelectHomes.stack_words (call_function b)) = stack s /\
  limit s - stack_slack + 8 <= stack t /\ tls t = tls s /\ limit t = limit s /\
  top_link s t = top_link s s /\ borrowed c b /\ intact u.
Lemma shape u : anchor u -> stack t < stack s /\ limit s - stack_slack + 8 <= stack t /\
  tls t = tls s /\ limit t = limit s /\ top_link s t = top_link s s /\ borrowed c b /\ intact u.
Proof.
  unfold anchor,RootKind.anchor. destruct (PacketRoot.adapter c).
  - intros (pl & p & pc & _ & _ & _ & _ & (_ & (N & _ & SP & L & T & D & H & _) & _) & _ & _ & Loan & _ & _ & _ & _ & Keep).
    fold s t in SP. split; [lia|]. exact (conj L (conj T (conj D (conj H (conj Loan Keep))))).
  - intros (_ & SP & Rest). split; [|exact Rest]. unfold stack_bytes,SelectHomes.stack_words in SP.
    unfold typed_locations in SP. match goal with |- _ => match type of SP with context [bank_locations ?ks ?rs 0 0] =>
      pose proof (SelectCrossStack.bank_span ks rs 0 0) as Span; destruct (bank_locations ks rs 0 0) as [[ls hi] last] end end.
    cbn [fst snd] in SP. destruct Span as [Size _]. unfold sixteen in SP.
    assert (0 <= (hi+1)/2) by (apply Z.div_pos;lia). lia.
Qed.
Lemma carry u v : anchor u -> intact v -> anchor v.
Proof.
  unfold anchor,RootKind.anchor. destruct (PacketRoot.adapter c).
  - intros (pl & p & pc & A & B & C & D & R & F & G & L & I & J & K & M & _) V.
    exists pl,p,pc. do 12 (split; [assumption|]). exact V.
  - intros (A & B & C & D & E & F & G & _) V. do 7 (split; [assumption|]). exact V.
Qed.
Lemma frame u z : anchor u -> within b z -> within (PacketTransfer.physical c) z /\
  forall v, local_bytes z u v -> anchor v.
Proof.
  intros A [Lo Lim]. destruct (shape _ A) as (Low & _ & _ & Eq & _ & _ & Keep).
  fold t in Lo,Lim. split.
  - change (stack z <= stack s /\ limit z = limit s). split; [lia|now rewrite Lim,Eq].
  - intros v Bytes. apply (carry u v A). intros x X. rewrite Bytes by (right;left;unfold window in X;lia). exact (Keep x X).
Qed.
Hypothesis Test : BufferedOrigin.buffered c = true.
Lemma subloan u x : anchor u -> lent b x -> BufferedOrigin.lent c x.
Proof.
  intro A. destruct (shape _ A) as (Low & _ & TLS & Limit & _ & [Eq|Args] & _); [unfold t,s in Low;rewrite Eq in Low;lia|].
  unfold BufferedOrigin.lent. rewrite Test. change (lent b x -> limit s - stack_slack <= x < stack s + 8 + 8*0 \/ tls s <= x < tls s + 24 \/ cc s x).
  unfold lent,typed_locations. cbn zeta. fold t. unfold cc. rewrite TLS,Limit.
  unfold inputs,typed_locations in Args.
  match goal with |- context [bank_locations ?ks ?rs 0 0] =>
    pose proof (SelectCrossStack.bank_span ks rs 0 0) as Span; destruct (bank_locations ks rs 0 0) as [[ls hi] last] end.
  cbn [fst snd] in Args |- *. destruct Span as [Size Slots].
  intros [X|X]; [|now right]. left.
  destruct (Z.eq_dec hi 0); [lia|]. specialize (Args (hi-1) (proj2 (Slots (hi-1)) ltac:(lia))). fold t s in Args. lia.
Qed.
Lemma range u x : FixedSender.ready w md c how -> anchor u -> window x ->
  reserved s x /\ ~ (tls s <= x < tls s + 24) /\ ~ cc s x.
Proof.
  intros R A X. destruct (shape _ A) as (_ & Low & _).
  destruct (FixedPublic.limits _ _ _ _ R Test) as (_ & Apart & _ & _ & (_ & CC) & _).
  fold s in Apart,CC. unfold window in X. split; [left;lia|]. split; [lia|].
  intro C. apply (proj2 (CC x C)). lia.
Qed.
End Entry.
