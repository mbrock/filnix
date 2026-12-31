(** A caller that sends a short packet never resumes. We keep the
    caller's IR state while the machine follows the adapter's failure
    path in the other file. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout EmitObject Amd64Word Amd64Machine Amd64Memory Amd64Step Amd64Asm
 Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditDecode Amd64AuditEffect Amd64AuditDecodeProof
 Amd64LoopGuard Gimso SelectRep SelectTerms SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews
 SelectGenericEntry SelectStubFrame.
From Backend Require Refusal JointInvariant NextChoice DirectManifest BufferedOrigin LinkedIR.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require Import PointerPath.
Section Visit.
Context {extra : list Values.ptr}.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable rel : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable first : function_call.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Lemma visit rest j i D c how p u cfg : path files locate rel j c p u ->
  BufferedOrigin.reaches_from how (LinkedIR.E_link_roots extra L) (env (files i)) c cfg ->
  JointInvariant.visit (extra:=extra) raw locate rel V providers first rest j i D c how p u.
Proof.
  intros Path Reach. exists (path files locate rel j c). split; [exact Path|]. intros r t Here.
  destruct (info _ _ _ _ _ _ _ Here) as (Dec & Safe & (op & suf & args & At) & Next).
  split.
  - intro Full. split; [exact Dec|]. split.
    + intros o s a E h. destruct (Next o s a h E) as [End|(q & v & Step & _)]; do 2 eexists; eassumption.
    + split; [|split].
      * intros o s a h x v E Step. destruct (Next o s a h E) as [Go|(q & y & Go & _)]; discriminate (eq_trans (eq_sym Go) Step).
      * intros o s a h k q v E Step. destruct (Next o s a h E) as [Go|(z & y & Go & _)]; discriminate (eq_trans (eq_sym Go) Step).
      * exists cfg. split; [exact Reach|]. intros a Touch. left. destruct (Safe a Touch) as (_ & Low & High). left. left. intuition lia.
  - split; [intros n E;discriminate (eq_trans (eq_sym At) E)|]. intros o s a h k q change v E Step.
    destruct (Next o s a h E) as [Go|(z & y & Go & P)]; pose proof (eq_trans (eq_sym Go) Step) as Same; [discriminate|].
    inversion Same; subst. split; [reflexivity|exact P].
Qed.
End Visit.
