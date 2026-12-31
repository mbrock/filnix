(** The adapter saves its return address and registers above the private
    [[frame]]. Stack writes, heap updates and runtime calls must leave
    those bytes intact until the private body returns. *)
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
Record setup : Prop := {
  ready : PacketRoot.Generic.ready w md c;
  root : ProviderRoot.root c b;
  loan : PacketRoot.backed c t;
  tables : metadata_kept w s t;
  body : call_function b = SelectHomes.private_body (call_function c)
}.
Definition window x := stack t <= x < stack s + 8.
Definition intact u := forall x, window x -> bytes u x = bytes t x.
Hypothesis Start : setup.
Lemma limits : 0 <= limit s - stack_slack /\
  (tls s + 24 <= limit s - stack_slack \/ stack s + 8 <= tls s) /\
  (forall x, limit s - stack_slack <= x < stack s + 8 \/ tls s <= x < tls s + 24 -> mapped s x = true) /\
  origin_tables w md s.
Proof.
  destruct (PacketRoot.Generic.initial_call _ _ _ (ready Start)) as
    (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & args & pl & rc & K & ro & _ & _ & _ & _ & (Low & Apart & Pages) & _ & _ & _ & _ & _ & Origins & _).
  exact (conj Low (conj Apart (conj Pages Origins))).
Qed.
Lemma subloan x : lent b x -> PacketRoot.lent c x.
Proof.
  pose proof (ProviderRoot.below _ _ (root Start)) as Low.
  destruct (root Start) as (A & (_ & _ & _ & _ & TLS & Limit & _) & [Eq|Args]); [rewrite Eq in Low;lia|].
  unfold PacketRoot.lent,PacketRoot.stack_end. rewrite A.
  unfold lent,typed_locations. cbn zeta. unfold cc. rewrite TLS,Limit.
  unfold inputs,typed_locations in Args.
  match goal with |- context [bank_locations ?ks ?rs 0 0] =>
    pose proof (SelectCrossStack.bank_span ks rs 0 0) as Span; destruct (bank_locations ks rs 0 0) as [[ls hi] last] end.
  cbn [fst snd] in Args |- *. destruct Span as [Size Slots].
  intros [X|X]; [|now right]. left.
  destruct (Z.eq_dec hi 0); [lia|]. specialize (Args (hi-1) (proj2 (Slots (hi-1)) ltac:(lia))). lia.
Qed.
Lemma backing u : PacketRoot.backed c u -> backed b u.
Proof. intros M x X. rewrite M by now apply subloan. symmetry. apply (loan Start),subloan,X. Qed.
Lemma range x : window x -> reserved s x /\ ~ (tls s <= x < tls s + 24) /\ ~ cc s x.
Proof.
  destruct (root Start) as (_ & (_ & _ & _ & Low & _) & _). fold s t in Low.
  destruct limits as (_ & Apart & _). unfold window. intro X.
  split; [left;lia|]. split; [lia|]. intro C.
  apply (proj2 (proj2 (PacketRoot.Generic.initial_cc _ _ _ (ready Start)) x C)). fold s. lia.
Qed.
Lemma private u v : private_change t u v -> intact u -> intact v.
Proof.
  intros Change Old x X. rewrite <- Old by assumption. refine (proj1 (Change x _)).
  destruct (range _ X) as (_ & Apart & Away). destruct (root Start) as (_ & (_ & _ & _ & _ & TLS & _) & _).
  unfold cc,t. rewrite TLS. fold s t. unfold window in X. intuition lia.
Qed.
Lemma heap l u v K ro arr : retained_on w md c l u K ro arr ->
  (forall x, bytes v x <> bytes u x -> exists i obj, K i /\ object_region i (m_regions (lc_mem l)) = Some obj /\
    (addr i - 16 <= x < r_end obj \/ in_array arr i obj x \/ exists a q, box_at (lc_mem l) arr u i a q /\ q <= x < q+16)) ->
  intact u -> intact v.
Proof.
  intros H Write Old x X. rewrite <- Old by assumption. destruct (Z.eq_dec (bytes v x) (bytes u x)) as [Eq|Ne]; [exact Eq|].
  destruct (Write x Ne) as (i & obj & Keep & Found & Touch).
  destruct (protected_at _ _ _ _ _ _ _ _ H x (protect_reserved _ _ _ _ _ _ _ (proj1 (range x X))) i obj Keep Found)
    as (Payload & Array & Box). destruct Touch as [P|[A|(a & q & B & Q)]]; [lia|contradiction|specialize (Box a q B);lia].
Qed.
Lemma service name u v : borrowed_storage w (PacketTransfer.physical c) name u v ->
  (forall x, window x -> private_byte w name u x) -> intact u -> intact v.
Proof.
  intros (_ & Same & _) Safe Old x X. rewrite <- Old by assumption.
  destruct (range _ X) as (R & Apart & _). apply Same; [|exact Apart|now apply Safe].
  apply (proj1 (PacketTransfer.physical_loan c _ (proj1 (root Start)))).
  unfold PacketRoot.lent,PacketRoot.stack_end. rewrite (proj1 (root Start)). unfold reserved,s in R. now rewrite Z.mul_0_r,Z.add_0_r.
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
