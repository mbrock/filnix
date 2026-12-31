(** The adapter saves its return address and registers above the private
    [[frame]]. Stack writes, heap updates and runtime calls must leave
    those bytes intact until the private body returns. *)
From Backend Require BufferedFrame FixedSender.
From Backend Require BufferedOrigin Asm.
From Stdlib Require Import List ZArith Lia Relations.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64File
  Amd64Procedure Amd64AuditCompiler Located Gimso SelectRep SelectStack SelectTerms SelectRuntime
  SelectRetained SelectHeap SelectFootprint SelectDriver SelectInv SelectRouting.
From Backend Require ProviderRoot SelectCrossStack PacketRoot PacketTransfer SelectHomes.
Local Open Scope Z_scope.
Section Window.
Context (w : world) (md : Syntax.module) (c b : function_call).
Let s := call_machine c.
Let t := call_machine b.
Definition window x := stack t <= x < stack s + 8.
Definition intact u := forall x, window x -> bytes u x = bytes t x.
Context (os : list (list (list Asm.line))) {rt : linkage} (a : addresses rt (output_lines os))
  (tail : function_call -> function_call -> Prop) (how : BufferedOrigin.binding) (start : machine).
Hypothesis Test : BufferedOrigin.buffered c = true.
Hypothesis Ready : FixedSender.ready w md c how.
Hypothesis Base : BufferedFrame.anchor w md os a tail c b start.
Let range := BufferedFrame.range w md os a tail how c b Test start.
Lemma private u v : private_change t u v -> intact u -> intact v.
Proof.
  intros Change Old x X. rewrite <- Old by assumption. refine (proj1 (Change x _)).
  destruct (range _ Ready Base X) as (_ & Apart & Away). destruct (BufferedFrame.shape _ _ _ _ _ _ _ _ Base) as (_ & _ & TLS & _).
  unfold cc in Away |- *. fold t s in TLS. fold s in Apart,Away. rewrite TLS. unfold window in X. intuition lia.
Qed.
Lemma heap l u v K ro arr : retained_on w md c l u K ro arr ->
  (forall x, bytes v x <> bytes u x -> exists i obj, K i /\ object_region i (m_regions (lc_mem l)) = Some obj /\
    (addr i - 16 <= x < r_end obj \/ in_array arr i obj x \/ exists a q, box_at (lc_mem l) arr u i a q /\ q <= x < q+16)) ->
  intact u -> intact v.
Proof.
  intros H Write Old x X. rewrite <- Old by assumption. destruct (Z.eq_dec (bytes v x) (bytes u x)) as [Eq|Ne]; [exact Eq|].
  destruct (Write x Ne) as (i & obj & Keep & Found & Touch).
  destruct (protected_at _ _ _ _ _ _ _ _ H x (protect_reserved _ _ _ _ _ _ _ (proj1 (range x Ready Base X))) i obj Keep Found)
    as (Payload & Array & Box). destruct Touch as [P|[A|(p & q & B & Q)]]; [lia|contradiction|specialize (Box p q B);lia].
Qed.
Lemma service name u v : borrowed_storage w (PacketTransfer.physical c) name u v ->
  (forall x, window x -> private_byte w name u x) -> intact u -> intact v.
Proof.
  intros (_ & Same & _) Safe Old x X. rewrite <- Old by assumption.
  destruct (range _ Ready Base X) as (R & Apart & _). apply Same; [|exact Apart|now apply Safe].
  change (limit s - stack_slack <= x < stack s + 8 + 8*0 \/ tls s <= x < tls s + 24 \/ cc s x). now rewrite Z.mul_0_r,Z.add_0_r.
Qed.
Inductive write : machine -> machine -> Prop :=
| spill u v : private_change t u v -> write u v
| store l u v K ro arr : retained_on w md c l u K ro arr ->
  (forall x, bytes v x <> bytes u x -> exists i obj, K i /\ object_region i (m_regions (lc_mem l)) = Some obj /\
    (addr i - 16 <= x < r_end obj \/ in_array arr i obj x \/ exists a q, box_at (lc_mem l) arr u i a q /\ q <= x < q+16)) -> write u v
| helper name u v : borrowed_storage w (PacketTransfer.physical c) name u v ->
  (forall x, window x -> private_byte w name u x) -> write u v.
Theorem across u v : clos_refl_trans _ write u v -> intact u -> intact v.
Proof. induction 1 as [u v W|u|u v r _ A _ B]; auto. destruct W; [eapply private|eapply heap|eapply service]; eassumption. Qed.
End Window.
