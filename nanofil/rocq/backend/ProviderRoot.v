(** The IR has no caller between a variadic function and its public
    [[fast-generic-convention|adapter]]. The processor has one. We root the ordinary chain at
    the private entry and keep the adapter's saved words above it. *)
From Backend Require BufferEntry.
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Located Gimso SelectRep SelectStack
  SelectTerms SelectRuntime SelectReturn SelectAdapterExit PacketBodyCut.
From Backend Require PacketRoot SelectFramed.
Import ListNotations.
Local Open Scope Z_scope.

Section Root.
Variable c inner : function_call.
Let s := call_machine c.
Let b := call_machine inner.
Let drop := PacketRoot.drop (call_function c).
Definition root := PacketRoot.adapter c = true /\ private_frame s b drop /\ borrowed c inner.

Lemma below : root -> stack b < stack s.
Proof. intros (_ & (Nonneg & _ & SP & _) & _). lia. Qed.

Lemma nested md cs current v links m u p n need : root ->
  chain md b cs (call_machine current) v links -> borrowed inner current ->
  FileCall.owned current m u p n need -> BufferEntry.owned c m u p n need.
Proof.
  intros R Chain View Access. pose proof (below R) as Low.
  destruct R as (_ & (_ & _ & _ & _ & TLS & Limit & _) & Args).
  destruct (local_owned md inner current cs v links m u p n need Chain View Access)
    as [Stack|[Thread|[[Read (i & Arg & Lo & Hi)]|Heap]]]; unfold BufferEntry.owned; fold s.
  - left. fold b in Stack. intuition lia.
  - right. left. now rewrite <- TLS.
  - destruct Args as [Same|Args]; [unfold b,s in Low; rewrite Same in Low; lia|].
    specialize (Args i Arg). fold s b in Args. fold b in Lo,Hi. left. intuition (lia || congruence).
  - right. right. right. now rewrite <- TLS.
Qed.

Lemma private u v : root -> private_change b u v -> private_change s u v.
Proof.
  intros R Change x Away. pose proof (below R). destruct R as (_ & (_ & _ & _ & _ & TLS & Limit & _) & _).
  apply Change. unfold cc. rewrite TLS,Limit. unfold cc in Away. intuition lia.
Qed.

Lemma saved v : root -> (forall x, stack b + 8 <= x < stack s + 8 -> bytes v x = bytes b x) -> saves s v.
Proof.
  intros (_ & (Size & _ & SP & _ & _ & _ & _ & _ & _ & A & B & C & D) & _) Same.
  unfold saves. repeat split; [rewrite <- A|rewrite <- B|rewrite <- C|rewrite <- D];
    apply read_at_agree; intros i I; cbn in I; apply Same; lia.
Qed.

Lemma pop v pc : root -> SelectFramed.restored inner pc v ->
  (forall x, stack b + 8 <= x < stack s + 8 -> bytes v x = bytes b x) ->
  stack v + drop = stack s - 24 /\ get_reg S64 RBX v = tls s /\
  (forall x, In x [RBP;R14;R15] -> get_reg S64 x v = get_reg S64 x s) /\
  top_link s v = top_link s s /\ extra_words true s v (stack v + drop) /\
  word_at v (stack s - 8) = get_reg S64 RBX s /\ word_at v (stack s) = caller_pc s.
Proof.
  intros R (_ & SP & BP & Kept & Top) Same. pose proof (saved _ R Same) as [A [B [C D]]].
  destruct R as (_ & (Size & _ & Gap & _ & TLS & _ & Head & BX & Reg & _) & _).
  fold b in SP,BP,Kept,Top. pose proof (get_reg_range S64 RSP s) as High. fold (stack s) in High.
  pose proof (get_reg_range S64 RSP b) as Low. fold (stack b) in Low. rewrite wrap_small in SP by lia.
  split; [lia|]. split; [rewrite <- BX; exact (Kept HRbx (or_introl eq_refl))|].
  split.
  - intros x X. rewrite <- Reg by assumption. destruct X as [<-|[<-|[<-|[]]]]; [exact BP| |].
    + exact (Kept HR14 ltac:(cbn;auto)).
    + exact (Kept HR15 ltac:(cbn;auto 6)).
  - split; [unfold top_link in *; rewrite TLS in Top; now rewrite Top|].
    split; [|now split]. cbn [extra_words]. replace (stack v+drop) with (stack s-24) by lia.
    replace (stack s-24+8) with (stack s-16) by lia. now split.
Qed.
End Root.
Print Assumptions nested.
Print Assumptions pop.
