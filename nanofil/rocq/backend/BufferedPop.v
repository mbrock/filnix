(** The fixed [[fast-generic-convention|adapter]] must recover the saved RBX and the public return word.
    The arity check bounds the private stack arguments that separate those words from the body. *)
From Backend Require BufferEntry.
From Stdlib Require Import List ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome Amd64Procedure Amd64File
  Amd64StaticUsesLines Located LocatedAllocation Gimso OpenLocated SelectRep SelectTerms SelectStack SelectHeap SelectFootprint
  SelectRuntime SelectRetained SelectContext SelectMap SelectReturn SelectFramed SelectAdmission SelectDriver SelectFramedSafety
  SelectFile SelectAdapterExit SelectRelease SelectAdapterResume SelectRouting PacketBodyCut.
From Backend Require SelectInv SelectFileExit PacketRoot Ledger ProviderResult ProviderDelivery ProviderRoot ProviderFinish ColdOrigin SelectSnapshotLines ProviderTail.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require SelectHomes SelectGenericLines BufferedOrigin.
From Backend Require Import Amd64LoopGuard Amd64Flow Asm Amd64AuditCompiler.
From Backend Require FixedAnchor FixedActivation BufferedBase.
Definition drop c := stack_bytes (SelectHomes.stack_words (call_function c)).
Definition kinds c := In (fn_ret (call_function c)) [RVoid;RClass W;RClass L;RClass P;RClass Double].
Lemma bounds w md c how : FixedActivation.fixed_ready w md c how -> kinds c /\ 0 <= drop c <= 496.
Proof.
  intros (_ & site & xs & (_ & _ & _ & _ & _ & _ & _ & _ & _ & words & K & ro & fr & (Check & Count & _) & _) & _).
  unfold BufferEntry.check in Check. repeat rewrite Bool.andb_true_iff in Check.
  destruct Check as [[[[Size _] _] Kind] _]. apply Nat.leb_le in Size. split.
  - change (BufferEntry.result_ok (fn_ret (call_function c)) = true) in Kind.
    unfold kinds. destruct (fn_ret _) as [k| | |]; try destruct k; cbn in *; intuition discriminate.
  - unfold drop. pose proof (FixedActivation.pop_bound _ (Nat.le_trans _ _ _ Count Size)) as H. cbn [BufferedOrigin.with_arguments call_function] in H. lia.
Qed.
Section Pop.
Context {rt code} (a : addresses rt code) (cut : nat -> bool) (c inner : function_call) (pc : nat).
Let b := call_machine inner.
Let s := call_machine c.
Definition at_tail :=
  kinds c /\ 0 <= drop c <= 496 /\ stack b + 16 + drop c = stack s /\
  word_at b (stack s - 8) = get_reg S64 RBX s /\ get_reg S64 RBX b = tls s /\
  (forall r, In r [RBP;R12;R13;R14;R15] -> get_reg S64 r b = get_reg S64 r s) /\
  word_at b (stack s) = caller_pc s /\ caller_pc b = address_of a pc /\ line_at a (address_of a pc) = Some pc /\
  exists res, Abi.adapter_return (fn_ret (call_function c)) = Some res /\
    let lines := SelectGenericLines.epilogue (call_label c) res (drop c) in
    placed_at code pc lines /\ forall j, (pc <= j < pc + List.length lines)%nat -> cut j = false.
Lemma pop v : at_tail -> BufferedBase.root c inner -> SelectFramed.restored inner (address_of a pc) v ->
  (forall x, stack b + 8 <= x < stack s + 8 -> bytes v x = bytes b x) ->
  stack v + drop c = stack s - 8 /\ get_reg S64 RBX v = tls s /\
  (forall x, In x [RBP;R12;R13;R14;R15] -> get_reg S64 x v = get_reg S64 x s) /\
  top_link s v = top_link s s /\ word_at v (stack s - 8) = get_reg S64 RBX s /\ word_at v (stack s) = caller_pc s.
Proof.
  intros (_ & Amount & Gap & Save & BX & Reg & Ret & _) (_ & _ & TLS & _ & Head & _) (_ & SP & BP & Kept & Top) Same.
  fold b s in SP,BP,Kept,Top,TLS,Head. pose proof (get_reg_range S64 RSP s) as High. fold (stack s) in High.
  pose proof (get_reg_range S64 RSP b) as Low. fold (stack b) in Low. rewrite wrap_small in SP by lia.
  split; [lia|]. split; [rewrite <- BX; exact (Kept HRbx (or_introl eq_refl))|]. split.
  - intros x X. rewrite <- Reg by assumption. destruct X as [<-|[<-|[<-|[<-|[<-|[]]]]]]; [exact BP| | | |].
    + exact (Kept HR12 ltac:(cbn;auto)).
    + exact (Kept HR13 ltac:(cbn;auto)).
    + exact (Kept HR14 ltac:(cbn;auto)).
    + exact (Kept HR15 ltac:(cbn;auto 6)).
  - split; [unfold top_link in *; rewrite TLS in Top; now rewrite Top|].
    rewrite <- Save,<- Ret. split; apply read_at_agree; intros i I; cbn in I; apply Same; lia.
Qed.
End Pop.
Lemma position w md os rt (a : addresses rt (output_lines os)) how c inner u :
  FixedAnchor.anchor w md os a how c inner u -> exists pc, at_tail a (cuts os md) c inner pc.
Proof.
  intros [(R & (tag & need & ws & res & pc & Obj & Eq & Addr & Line & Here & Open) & Save & BX & Reg & Ret & _) [Gap _]].
  destruct (bounds _ _ _ _ R) as [Allowed Amount].
  assert (Fn : call_function inner = call_function c) by (rewrite Eq at 1; reflexivity).
  rewrite Fn in Gap. exists pc. unfold at_tail. do 9 (split; [assumption|]). exists res. split; [|now split].
  unfold Abi.public_object in Obj. destruct (Abi.adapter_return _) as [r|]; [|discriminate].
  cbn in Obj. destruct (variadic_func _) in Obj; [discriminate|].
  destruct (Abi.signature _ _) in Obj; [|discriminate]. cbn in Obj. destruct (_ =? _) in Obj; congruence.
Qed.
