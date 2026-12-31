(** A named call can use the same machine instruction as a call through
    a function pointer. The named route identifies the target, so we
    can rule out a generic miss at that instruction without restricting
    other calls in the file. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRuntime SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require BufferedOrigin BufferEntry DirectManifest NextChoice Push JointInvariant GenericMiss.
Lemma ordinary w md c how : BufferedOrigin.source w md c how ->
  BufferedOrigin.buffered c = false -> how = BufferedOrigin.ordinary.
Proof.
  destruct how; [reflexivity|]. intros (_ & Label & _).
  unfold BufferedOrigin.buffered,BufferEntry.buffer. rewrite Label,String.eqb_refl,orb_true_r. discriminate.
Qed.
Section Image.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Lemma named {extra} i D j q x p u o how d child bound receive :
  nth_error (code (files i)) p = Some x -> JointInvariant.form raw V providers i D j q x u ->
  ~ GenericMiss.miss_roots files locate relocate V L extra i p u j q D o how d child bound receive.
Proof.
  intros At Form (inner & site & cfg & F & ys & ws & fr & (Line & No & _) & _).
  rewrite At in Line. injection Line as ->.
  destruct Form as [[s Bad]|[[s Bad]|[_ (n & b & Row & Low & Fast & Symbol & Label)]]]; try discriminate.
  exact (No n b Row Low Fast Symbol Label).
Qed.
End Image.
