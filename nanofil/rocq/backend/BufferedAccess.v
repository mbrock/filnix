(** The collector borrows stack pages and follows registered roots.
    Neither operation depends on which arguments the adapter converted. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Semantics.
From Backend Require Import Asm Amd64Word Amd64Machine Located SelectTerms SelectRuntime SelectRep SelectRetained SelectFootprint.
From Backend Require BufferedBase BufferedOrigin BufferBody BufferEntry FixedSender PacketRoot.
Local Open Scope Z_scope.

(** The stack pointer identifies the return slot on entry. Once the
    prologue has saved the old frame pointer, RBP points one word below it. *)
Definition level l v := match lf_at (lc_frame l) with
  | Enter _ None => stack v
  | _ => get_reg S64 RBP v + 8 end.

Definition pages c := let s := call_machine c in
  0 <= limit s - stack_slack /\ (tls s + 24 <= limit s - stack_slack \/ stack s + 8 <= tls s) /\
  (forall x, limit s - stack_slack <= x < stack s + 8 \/ tls s <= x < tls s + 24 -> mapped s x = true) /\
  inline_space c /\ stack s + 8 <= size_modulus S64.

Definition ready w md c := BufferedOrigin.buffered c = true /\ preservation w md c /\ pages c /\
  (exists K, caller_roots w K (call_machine c) (call_memory c)) /\
  (PacketRoot.Generic.ready w md c \/ BufferEntry.label (call_function c) = Some (call_label c) /\ BufferBody.body w md c).

Lemma ordinary w md c : BufferedBase.ready w md c -> ready w md c.
Proof.
  intro R. destruct (BufferedBase.limits _ _ _ R) as (Low & Apart & Map & _ & Rest).
  refine (conj (proj1 R) (conj (BufferedBase.preserve _ _ _ R) (conj (conj Low (conj Apart (conj Map Rest)))
    (conj (BufferedBase.callers _ _ _ R) _)))).
  destruct (BufferedBase.cases _ _ _ R) as [G|(h & _ & site & xs & (_ & _ & Label & Body & _) & _)]; auto.
Qed.
Lemma preserve w md c : ready w md c -> preservation w md c.
Proof. intros (_ & P & _). exact P. Qed.
Lemma callers w md c : ready w md c -> exists K, caller_roots w K (call_machine c) (call_memory c).
Proof. intros (_ & _ & _ & K & _). exact K. Qed.
Lemma limits w md c : let s := call_machine c in ready w md c ->
  0 <= limit s - stack_slack /\ (tls s + 24 <= limit s - stack_slack \/ stack s + 8 <= tls s) /\
  (forall x, limit s - stack_slack <= x < stack s + 8 \/ tls s <= x < tls s + 24 -> mapped s x = true) /\
  origin_tables w md s /\ inline_space c /\ stack s + 8 <= size_modulus S64.
Proof. intros s (_ & P & (L & A & M & R) & _). exact (conj L (conj A (conj M (conj (entry_origins _ _ _ P) R)))). Qed.

Record setup w md c b : Prop := {
  public : ready w md c;
  private_root : BufferedBase.root c b;
  loan : FixedSender.backed c (call_machine b)
}.
Lemma prepared w md c b : BufferedBase.setup w md c b -> setup w md c b.
Proof. intros [R Shape Map _ _ _]. constructor; [exact (ordinary _ _ _ R)|exact Shape|exact Map]. Qed.
