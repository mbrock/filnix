(** A [[getter]] reads the provider's code while the caller waits.
    The caller's initial IR frame still explains the getter's stack loan. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRuntime SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require BufferedOrigin DirectManifest NextChoice BufferEntry JointInvariant JointAudit.
Import ListNotations.
Local Open Scope string_scope.

Section PrivateRoots.
Context {extra : list Values.ptr}.
Section State.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable first : function_call.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Variable i j : id.
Variable D : footprint.
Variable c : function_call.
Variable how : BufferedOrigin.binding.
Variable p : nat.
Variable receive : machine -> Prop.
Let B := files j.

(** A getter can skip a label, execute an instruction, return to the
    saved caller or stop in a runtime helper. It cannot push a child. *)
Definition runs (state:nat -> machine -> Prop) := forall r t, state r t ->
  recognised (code B) r /\ progress files locate relocate j r t /\
  (forall ir access, amd64_attempts (addr B) r t access -> owns BufferEntry.owned (rt B) (code B) c ir t access) /\
  ((exists op suf args, nth_error (code B) r = Some (Ins op suf args)) \/
    exists label, nth_error (code B) r = Some (Label (LSym label)) /\ state (S r) t) /\
  forall op suf args h a z, nth_error (code B) r = Some (Ins op suf args) ->
    step files locate relocate j r h (Ins op suf args) t = Some (a,z) ->
    (exists k, a = next j k None /\ state k z) \/
    (a = next i (S p) (Some (back j i (S p) z)) /\ receive z) \/
    exists key why, a = done (RuntimeStop key why).

(** The caller and the getter run in different files. A return from
    the getter therefore resumes the waiting caller without ending
    the caller's own IR execution. *)
Lemma package rest q v state : i <> j -> validated (program (files i)) ->
  BufferedOrigin.source (active_world V i D) (program (files i)) c how -> runs state -> state q v ->
  JointInvariant.visit (extra:=extra) raw locate relocate V providers first ((Suspend i (S p) D c receive,how)::rest) j i D c how q v.
Proof.
  intros Apart Valid Src Run Start. destruct (JointAudit.frame _ _ _ _ Valid Src) as (_ & fr & Frame).
  exists state. split; [exact Start|]. intros r t Here.
  destruct (Run _ _ Here) as (Rec & Prog & Own & Line & Steps). split.
  - intro Full. split; [exact Rec|]. split; [exact Prog|]. split.
    + intros op suf args h x z At Step. destruct (Steps _ _ _ _ _ _ At Step) as [(k & Bad & _)|[[Bad _]|(key & why & Bad)]]; discriminate.
    + split.
      * intros op suf args h dst pc z At Step _. destruct (Steps _ _ _ _ _ _ At Step) as [(k & Bad & _)|[[Back Accept]|(key & why & Bad)]]; try discriminate.
        inversion Back; subst. exists (Suspend i (S p) D c receive),how,rest.
        repeat first [reflexivity|assumption|split]. intro Eq. contradiction.
      * exists (mkConfig fr [] (call_memory c) 0%Z). split.
        -- exists fr,0%Z. split; [exact Frame|constructor 2].
        -- intros access Attempt. left. now apply Own.
  - split.
    + intros n At. change (nth_error (code B) r = Some (Label (LSym n))) in At.
      destruct Line as [(op & suf & args & InsAt)|(label & LabelAt & Next)]; [congruence|exact Next].
    + intros op suf args h dst pc change z At Step. destruct (Steps _ _ _ _ _ _ At Step) as [(k & Next & Go)|[[Back Accept]|(key & why & Bad)]]; try discriminate.
      * inversion Next; subst. now split.
      * inversion Back; subst. exact I.
Qed.
End State.
End PrivateRoots.
