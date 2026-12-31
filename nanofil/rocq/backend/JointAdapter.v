(** The stack induction follows one machine step at a time. We apply
    it to calls that pass arguments directly and calls that borrow
    an argument buffer from the caller. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRuntime SelectRep SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require BufferedOrigin BufferedEvent DirectManifest NextChoice Push Spine StackWindow Joint PacketRoot.
From Backend Require PushPlan JointFamilies JointRoot.
From Backend Require FixedActivation.
Import ListNotations.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section AdapterProof.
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
Lemma initial : Joint.LocalRoot raw V providers start first ->
  FixedActivation.admission (at_file V start) (files start) first -> globals files V (call_memory first) ->
  forall p, label_pc (code (files start)) (call_label first) = Some p ->
  JointFamilies.Initial (extra:=extra) raw locate units relocate V providers start first p.
Proof.
  intros Reserve Fixed Rows p At. split; [exact At|]. split.
  - exists [],[],p. split; [now apply begin_at|]. split; [exact At|apply start_at].
  - split.
    + split; [exact I|]. split; [reflexivity|]. exists []. split; [now apply begin_at|constructor].
    + split; [exact (JointRoot.root _ _ _ _ _ Reserve Fixed Rows)|]. split.
      * exact (FixedActivation.initial _ _ _ Fixed).
      * split; [now left|exact (StackWindow.physical_initial _ _ _ Fixed)].
Qed.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Theorem adapter : JointFamilies.Adapter (extra:=extra) raw locate units relocate V providers start first Linked Services pointer.
Proof.
  intros Keeps Reserve Fixed Rows Begin Audit Label Inside Choose Every.
  pose (inv := JointInvariant.inv (extra:=extra) pointer raw locate units relocate V providers start first Linked Services).
  pose (actual := PushPlan.actual (extra:=extra) raw V providers).
  refine (Spine.safe (extra:=extra) files locate units relocate V L start first (BufferedOrigin.lender first) inv actual Keeps
    (StackWindow.physical_initial _ _ _ Fixed) _ Audit Label Inside _).
  - intros p At. pose proof (initial Reserve Fixed Rows p At) as Entry. left. split; [reflexivity|].
    exact (conj (proj1 (proj2 (proj2 Entry))) (Begin p Entry)).
  - exact (Push.push (extra:=extra) files locate units relocate V L start first (BufferedOrigin.lender first) inv actual Choose Every).
Qed.
End AdapterProof.
End PrivateRoots.
