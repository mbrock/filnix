(** A label or an instruction can advance the machine within one file.
    When a call enters another file, the caller must instead save enough
    information to resume after the callee returns. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRuntime SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require DirectManifest NextChoice BufferEntry PacketDriver.
From Backend Require JointFamilies JointInvariant JointPolicy.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Moves.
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
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Local Notation policy := (JointInvariant.policy (extra:=extra) pointer raw locate units relocate V providers start first).
Local Notation init := (JointInvariant.initial raw V providers).
Local Notation result := (PacketDriver.result (extra:=extra) raw V providers).

(** Skipping a label preserves the call depth and the machine state. *)
Theorem labels : JointFamilies.LabelStep (extra:=extra) raw locate units relocate V providers start first Linked Services pointer.
Proof.
  intros rest i caller D c how p u n H At.
  destruct H as [(Eq & (Tie & Back & log & R & Depth) & Entry & Finish & Cur)|(Ne & state & Here & More)].
  - left. split; [exact Eq|]. split.
    + split; [exact Tie|]. split; [exact Back|]. exists log. split; [eapply skip; eassumption|exact Depth].
    + split; [exact Entry|]. split; [exact Finish|].
      exact (JointPolicy.label (private:=extra) raw locate units relocate V providers i D how (policy i D) Linked (Services i) c
        (fun _ => BufferEntry.owned) (fun _ => result i D c) (init i c) p u n Cur At).
  - right. split; [exact Ne|]. exists state. split; [exact (proj1 (proj2 (More p u Here)) n At)|exact More].
Qed.

(** A step without a call event advances either the selected body or
    the adapter that is preparing its arguments. *)
Theorem inside : JointFamilies.Inside (extra:=extra) raw locate units relocate V providers start first Linked Services pointer.
Proof.
  intros rest i caller D c how p u op suf args h q v H At Step.
  destruct H as [(Eq & (Tie & Back & log & R & Depth) & Entry & Finish & Cur)|(Ne & state & Here & More)].
  - left. split; [exact Eq|]. split.
    + split; [exact Tie|]. split; [exact Back|]. exists log. split; [|exact Depth].
      exact (execute files locate relocate i c log i p u op suf args h i q None v R At Step).
    + split; [exact Entry|]. split; [exact Finish|].
      exact (JointPolicy.move (private:=extra) raw locate units relocate V providers i D how (policy i D) Linked (Services i) c
        (fun _ => BufferEntry.owned) (fun _ => result i D c) (init i c) p u op suf args h q v Cur At Step).
  - right. split; [exact Ne|]. exists state. split; [|exact More].
    exact (proj2 (proj2 (proj2 (More p u Here)) op suf args h i q None v At Step)).
Qed.

(** An adapter cannot issue this call. The selected body supplies the
    callee's entry and a continuation for the actual return path. *)
Theorem choose : JointFamilies.Choose (extra:=extra) raw locate units relocate V providers start first Linked Services pointer.
Proof.
  intros log i p u j q v Cross Cover rest caller D c how Why.
  pose proof Cross as (_ & _ & _ & op & suf & args & h & At & Step).
  destruct (Cover rest caller D c how Why) as [(Eq & (Tie & Back & Prefix) & Entry & Finish & Cur)|(Ne & state & Here & More)].
  2: { exact (False_rect _ (proj2 (proj2 (More p u Here)) op suf args h j q (Some (into i p u j q)) v At Step)). }
  subst caller. split; [reflexivity|].
  destruct (JointPolicy.choose (private:=extra) raw locate units relocate V providers i D how (policy i D) Linked (Services i) c
    (fun _ => BufferEntry.owned) (fun _ => result i D c) (init i c) p u op suf args h j q v Cur At Step)
    as (accept & [[Bad _]|[Physical Offer]] & Resume); [exact (False_rect _ Bad)|].
  destruct (Offer log rest v Cross At Why Entry Prefix) as (receive & who & d & child & bound & Child & Answer).
  exists receive,who,d,child,bound. split; [exact Child|]. intros t Rec Actual Full Replay.
  left. split; [reflexivity|]. split.
  - split; [exact Tie|]. split; [exact Back|]. destruct Prefix as (l & Run & Depth). exact (Replay i c l O Run Depth).
  - split; [exact Entry|]. split; [exact Finish|]. exact (Resume t (Answer t Rec Actual Full Replay) Replay).
Qed.
End Moves.
End PrivateRoots.
