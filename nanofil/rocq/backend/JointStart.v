(** The first function has no suspended caller. We show that the
    ordinary entry rule suffices to start the stack induction at
    the label that the loader chose. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRuntime SelectRep SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require BufferedOrigin BufferedEvent DirectManifest NextChoice Push Spine StackWindow Joint PacketRoot SelectReturn.
From Backend Require PushPlan JointFamilies JointRoot JointInvariant.
From Backend Require FixedActivation PacketTransfer BufferEntry.
Import ListNotations.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Start.
Context {count:nat}.
Context {pointer : JointInvariant.test count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable start : id.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let W := at_file V start.
Let D := registered_frame W.
Hypothesis Fixed : FixedActivation.admission W (files start) first.
Hypothesis Honest : honest W (rt (files start)).
Hypothesis Outside : locate (SelectReturn.caller_pc (call_machine first)) = None.
Hypothesis Returns : returns_outside (addr (files start)) first.
Hypothesis Space : PacketRoot.stack_space W (BufferedOrigin.lender first).
Hypothesis Roots : PrivateHeap.registered extra (call_memory first).
Lemma enter p : JointFamilies.Initial (extra:=extra) raw locate units relocate V providers start first p ->
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first start D first BufferedOrigin.ordinary /\
  JointInvariant.finish (extra:=extra) raw locate V providers first [] start D first BufferedOrigin.ordinary.
Proof.
  intros (_ & Called & _ & Account & Source & Frame & _). split.
  - split; [exact Called|]. split; [exact Account|]. split; [exact Source|].
    split; [exact Honest|]. split; [exact Returns|]. split; [split; [reflexivity|intros; now split]|].
    split; [exact Frame|]. split; [exact Space|]. unfold BufferedOrigin.lender.
    unfold FixedActivation.admission in Fixed. destruct (BufferedOrigin.fixed_buffer first) eqn:B.
    + unfold BufferedOrigin.fixed_buffer in B. apply andb_true_iff in B as [Buf A]. apply negb_true_iff in A.
      unfold BufferedOrigin.buffered. rewrite Buf,orb_true_r. split; [|split; [congruence|exact Roots]].
      intros v _ x X. change (stack (call_machine first)+8 <= x < stack (call_machine first)+8+8*0)%Z in X. lia.
    + pose proof (BufferedEvent.fixed _ _ _ Fixed) as Plain. rewrite Plain. split.
      * exact (StackWindow.inside _ _ _ _ Fixed eq_refl (Z.le_refl _)).
      * unfold BufferedOrigin.buffered in Plain. apply orb_false_iff in Plain as [A _]. split; [congruence|exact Roots].
  - intros v _. rewrite Outside. now split.
Qed.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Lemma begin : JointInvariant.select (extra:=extra) pointer raw locate units relocate V providers start first Linked Services ->
  JointFamilies.Begin (extra:=extra) raw locate units relocate V providers start first Linked Services pointer.
Proof.
  intros Select p Init. destruct (enter p Init) as [Entry Finish].
  exact (conj Entry (conj Finish (Select _ _ _ _ p Entry (proj1 Init)))).
Qed.
End Start.
End PrivateRoots.
