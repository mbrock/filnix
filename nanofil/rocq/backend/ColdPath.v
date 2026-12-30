(** A [[getter]] can pass labels and call runtime helpers before it
    returns to another file. We build a path backwards from each
    return or stop and check every memory access along the way. *)
From Stdlib Require Import List String Bool ZArith Lia Relations.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics Dominance.
From Backend Require Plan Regs.
From Backend Require Import Asm Layout EmitData Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Asm
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64AuditDecode Amd64File Amd64Checks
  Amd64NativeHeap Amd64GetterLayout Amd64GetterCache Amd64GetterCold Located Gimso SelectTerms SelectRep SelectFile
  SelectDriver SelectRuntime SelectRetained SelectPoll SelectGetter SelectHelper SelectStack
  Amd64AuditTransfer Amd64AuditRegisters SelectReturn SelectMapKeep SelectAuxGetter.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
From Stdlib Require Fin.
From Backend Require Import SelectCold SelectCrossEdge ImageViews FunctionImage FileCuts ImageCold.
From Backend Require ImagePoint ImageOpcode.
Section Cold.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable D : footprint.
Variable i : id.
Variable c : function_call.
Let A := files i.
Let w := active_world V i D.
Let s := call_machine c.
Variable j : id.
Let B := files j.
Let W := active_world V j D.
Local Open Scope Z_scope.
Variable p : nat.
Variable u : machine.
Variable receive : machine -> Prop.
Variable q : nat.
Definition here r v := exists log, depth log O /\ reaches files locate relocate i c (into i p u j q :: log) j r v.

Inductive path : nat -> machine -> Prop :=
| label_path r v name : nth_error (code B) r = Some (Label (LSym name)) -> path (S r) v -> path r v
| line_path r v op suf args effect : let x := Ins op suf args in
    nth_error (code B) r = Some x -> file_decode (code B) x = Some effect ->
    (forall ir access, file_attempted (addr B) effect v (access_address access) (access_size access) (access_rights access) ->
      owns FileCall.owned (rt B) (code B) c ir v access) ->
    (forall name, x = ins0 "call" [plt name] -> local_call (code B) x = None /\
      foreign files locate relocate j x v = None /\ helper V D c j (reg64_at u RSI) name v) ->
    (forall h, exists a t, step files locate relocate j r h x v = Some (a,t) /\
      ((exists k, a = next j k None /\ path k t) \/
       (a = next i (S p) (Some (back j i (S p) t)) /\ receive t) \/
       exists name why, x = ins0 "call" [plt name] /\ a = done (RuntimeStop name why) /\ stopped files V D j name v why)) ->
    path r v.

Lemma covers : ready w (program A) c -> visits files locate relocate V D i c j p u receive path.
Proof.
  intros Ready r v P. cbv zeta. unfold progress. fold B.
  destruct P as [r v name At Tail|r v op suf args effect x At Decode Own Help Go].
  2: subst x.
  - split; [intros a b d E; rewrite At in E; discriminate|]. split; [intros a b d E; rewrite At in E; discriminate|].
    split; [right; now exists name|]. split.
    + intros ir access (a & b & d & e & E & _). rewrite At in E. discriminate.
    + split; [intros n E|intros a b d h act t E]; rewrite At in E; discriminate.
  - split; [intros a b d E; rewrite At in E; injection E as <- <- <-; now exists effect|]. split.
    + intros a b d E h. rewrite At in E. injection E as <- <- <-. destruct (Go h) as (k & t & G & _). now exists k,t.
    + split; [left; now exists op,suf,args|]. split.
      * intros ir access (a & b & d & e & E & Dec & Touch). rewrite At in E. injection E as <- <- <-.
        rewrite Decode in Dec. injection Dec as <-. unfold owns.
        rewrite (ImagePoint.fixed_owned _ _ _ _ _ _ (ImagePoint.fixed_not_adapter _ _ _ Ready)). now apply Own.
      * split.
        -- intros n E. rewrite At in E. injection E as -> -> ->. now apply Help.
        -- intros a b d h act t E G. rewrite At in E. injection E as <- <- <-.
           destruct (Go h) as (k & t' & Run & Next). rewrite Run in G. injection G as <- <-. exact Next.
Qed.

Lemma forward r v op suf args effect : let x := Ins op suf args in
  here r v -> nth_error (code B) r = Some x -> file_decode (code B) x = Some effect -> op <> "call" ->
  foreign files locate relocate j x v = None ->
  (forall ir access, file_attempted (addr B) effect v (access_address access) (access_size access) (access_rights access) ->
    owns FileCall.owned (rt B) (code B) c ir v access) ->
  (forall h, exists k t, file_step (addr B) h r x v = Some (Go k,t) /\ (here k t -> path k t)) -> path r v.
Proof.
  intros x (log & Depth & Reach) At Decode Other Local Own Go.
  eapply line_path; [exact At|exact Decode|exact Own|intros n E; injection E as Eq; contradiction|].
  intro h. destruct (Go h) as (k & t & Step & Tail).
  assert (Run : step files locate relocate j r h x v = Some (next j k None,t)).
  { pose proof (ImageOpcode.ordinary files locate relocate j op suf args v Other) as Silent.
    unfold ImagePolicy.leaves in Silent. fold x in Silent. rewrite Local in Silent.
    unfold step,routed_line. fold B. rewrite Local. destruct (outside_call _ _ _ _ _) ; [discriminate|]. now rewrite Step. }
  do 2 eexists. split; [exact Run|]. left. exists k. split; [reflexivity|]. apply Tail.
  exists log. split; [exact Depth|]. exact (FunctionImage.execute _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reach At Run).
Qed.
End Cold.
