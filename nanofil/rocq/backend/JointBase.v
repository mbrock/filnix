(** The loader must give each global a registered identity and keep the
    stack mapped even when a helper returns a new packet address. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow Amd64ProcedureLoop Amd64File Amd64Checks Amd64Aux Gimso SelectRep SelectFootprint SelectRuntime SelectLocalSpace SelectTerms ImageViews SelectCrossEdge FunctionImage MachineReplay.
From Backend Require ImageGraft ImageEnvironment DirectBuild ImageExtended InitialCaps SelectGetterExample DirectManifest NextChoice SelectImport Ownership Amd64GetterCold.
From Backend Require Import JointFiles JointWorld.
Import ListNotations PublishedData.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Lemma indices (i:Fin.t 4) : i=root \/ i=vi \/ i=wi \/ i=li.
Proof. pose proof (Ownership.full 4 i) as E. change (In i [root;vi;wi;li]) in E. cbn [In] in E. intuition. Qed.
Lemma sound (available : bool) : ImageEnvironment.library_sound T (JointFiles.runtime available).
Proof.
  intros r i b f [<-|[<-|[<-|[<-|[<-|[]]]]]] _ P; try discriminate.
  intros (u & t & o & Call & X & _ & Header & _).
  change ((if word_at u 4088 =? 4096+131*2^48 then Some (ImageEnvironment.pair_result 4096 u) else None) = Some t) in Call.
  destruct (_ =? _) eqn:Word; [|discriminate]. injection Call as <-. subst b.
  apply Z.eqb_eq in Word. exact (ImageGraft.function_tag 4096 u o f ltac:(lia) Word Header).
Qed.
Lemma maps (available : bool) : DirectBuild.stack_contract T (JointFiles.runtime available) first.
Proof.
  intros n u t _ E. change (helpers available n u = Some t) in E. unfold helpers,answer in E.
  repeat match type of E with context [if ?k then _ else _] => destruct k end; try discriminate; injection E as <-; auto.
Qed.
Lemma globals (available : bool) : ImageExtended.globals (files available) V (call_memory first).
Proof. intros i n g flag w _ _ Bad. discriminate. Qed.
Lemma ids (available : bool) i p : In p (map snd (ge_globals (env ((files available) i)))) -> InitialCaps.registered_cap memory (eq GlobalData) (ptr_cap p).
Proof.
  destruct (indices i) as [->|[->|[->| ->]]]; vm_compute; repeat (intros [<-|H0]; [first [exact I|exists obj; split; reflexivity]|revert H0]); contradiction.
Qed.
Lemma sources (available : bool) : InitialCaps.sources_ok (env ((files available) root)) (call_arguments first) memory.
Proof. split; [apply (ids available)|]. split; [intros; exact I|intros p E; contradiction]. Qed.
