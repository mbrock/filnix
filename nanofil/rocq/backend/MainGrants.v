(** A caller that passes arguments in a buffer still lends stack space to runtime helpers.
    In this two-file program only the poll helper needs a direct loan.
    The same loan works at entry and in calls that the program makes later. *)

From Stdlib Require Import List String ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow Amd64ProcedureLoop Amd64File Amd64Checks Gimso SelectRep SelectRuntime SelectTerms ImageViews SelectCrossEdge FunctionImage SelectImport SelectDriver.
From Backend Require ImageGraft ImageEnvironment DirectBuild ImageExtended DirectManifest NextChoice Ownership DirectGrants BufferedOrigin Joint ResolutionControl.
From Backend Require Import MainFiles MainReplay MainSpace.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition units (i : Fin.t 2) := ResolutionControl.same (Ownership.number 2 i).
Definition marks (_:Fin.t 2) := false.
Definition provide (_:Fin.t 2) (_:name) := false.
Lemma indices (i:Fin.t 2) : i=root \/ i=other.
Proof. pose proof (Ownership.full 2 i) as E. change (In i [root;other]) in E. cbn [In] in E. intuition. Qed.
Lemma sound : ImageEnvironment.library_sound T H.
Proof.
  intros r i x f [<-|[<-|[<-|[]]]] _ P; try discriminate.
  intros (u & t & o & Call & X & _ & Header & _).
  change ((if word_at u 4088 =? 4096+131*2^48 then Some (ImageEnvironment.pair_result 4096 u) else None) = Some t) in Call.
  destruct (_ =? _) eqn:Word; [|discriminate]. injection Call as <-. subst x.
  apply Z.eqb_eq in Word. exact (ImageGraft.function_tag 4096 u o f ltac:(lia) Word Header).
Qed.
Lemma maps : DirectBuild.stack_contract T H (BufferedOrigin.lender first).
Proof.
  intros n u t _ E. change (helper n u = Some t) in E. unfold helper in E.
  repeat match type of E with context [if ?k then _ else _] => destruct k end; try discriminate; injection E as <-; auto.
Qed.
Lemma globals : ImageExtended.globals files V (call_memory first).
Proof. intros i n g flag w _ _ Bad. discriminate. Qed.
Lemma locals : Joint.LocalRoot raw V providers root first.
Proof. intro Bad. discriminate. Qed.
Lemma packet : Joint.PacketLoad raw V providers locate relocate.
Proof.
  intros i site sig Check j base f q Owner Lower Found Label.
  unfold NextChoice.check in Check. cbn zeta in Check. rewrite Owner in Check.
  change (option_map snd (if name_eqb (site_name site) (fn_name worker) then Some (fn_name worker,other) else None) = Some j) in Owner.
  destruct (name_eqb _ _) eqn:E in Owner; [|discriminate]. apply term_eqb_eq in E. rewrite E in Check.
  destruct (find_fn _ _); discriminate.
Qed.
Lemma wanted i D n : In n (DirectGrants.names (files i) (active_world V i D)) -> n = Amd64Poll.poll_helper.
Proof. destruct (indices i) as [->| ->]; [intros [<-|[]];reflexivity|contradiction]. Qed.
Lemma guarded : DirectGrants.guarded_grants files V first locate relocate.
Proof. intros i c n v m w s _ _ N _. rewrite (wanted i empty_frame n N). intros. split; [now split|exact I]. Qed.
Lemma loans i D c : Joint.loans raw V providers locate relocate i D c.
Proof. intros n v m N. rewrite (wanted i D n N). intros. split; [now split|exact I]. Qed.
