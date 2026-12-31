(** The first function has no suspended caller. We show that the
    ordinary entry rule suffices to start the stack induction at
    the label that the loader chose. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRuntime SelectRep SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require BufferedOrigin BufferedEvent DirectManifest NextChoice Push Spine StackWindow Joint PacketRoot SelectReturn.
From Backend Require PushPlan JointFamilies JointRoot JointInvariant.
Import ListNotations.
Section Start.
Context {count:nat}.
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
Hypothesis Fixed : ready W (program (files start)) first.
Hypothesis Honest : honest W (rt (files start)).
Hypothesis Outside : locate (SelectReturn.caller_pc (call_machine first)) = None.
Hypothesis Returns : returns_outside (addr (files start)) first.
Hypothesis Space : PacketRoot.stack_space W first.
Lemma enter p : JointFamilies.Initial raw locate units relocate V providers start first p ->
  JointInvariant.entry raw locate units relocate V providers start first start D first BufferedOrigin.ordinary /\
  JointInvariant.finish raw locate V providers first [] start D first BufferedOrigin.ordinary.
Proof.
  intros (_ & Called & _ & Account & Source & Frame & _). split.
  - split; [exact Called|]. split; [exact Account|]. split; [exact Source|].
    split; [exact Honest|]. split; [exact Returns|]. split; [split; [reflexivity|intros; now split]|].
    split; [exact Frame|]. split; [exact Space|]. unfold BufferedOrigin.lender.
    pose proof (BufferedEvent.fixed _ _ _ Fixed) as B. rewrite B. split.
    + exact (StackWindow.inside _ _ _ _ Fixed eq_refl (Z.le_refl _)).
    + unfold BufferedOrigin.buffered in B. apply orb_false_iff in B as [NoAdapter _]. congruence.
  - intros v _. rewrite Outside. now split.
Qed.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Lemma begin : JointInvariant.select raw locate units relocate V providers start first Linked Services ->
  JointFamilies.Begin raw locate units relocate V providers start first Linked Services.
Proof.
  intros Select p Init. destruct (enter p Init) as [Entry Finish].
  exact (conj Entry (conj Finish (Select _ _ _ _ p Entry (proj1 Init)))).
Qed.
End Start.
