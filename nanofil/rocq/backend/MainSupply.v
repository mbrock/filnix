(** The two files call compiled code and a logging function that the library supplies.
    We check every call site so that the proof must account for a new library
    call if either file changes. *)

From Stdlib Require Import List String ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow Amd64ProcedureLoop Amd64File Amd64Checks Gimso SelectRep SelectRuntime SelectTerms ImageViews SelectCrossEdge FunctionImage SelectImport SelectDriver.
From Backend Require ImageGraft ImageEnvironment DirectBuild ImageExtended DirectManifest NextChoice Ownership DirectGrants BufferedOrigin Joint ResolutionControl.
From Backend Require Import MainFiles MainReplay MainSpace.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require Import Regs SelectContext SelectLibrary OpenIR.
From Backend Require LinkedRequests LibraryGeneric LinkedIR LibraryMixed LinkedSupply LibraryWords.
From Nanofil Require Import ExternalCalls.
From Backend Require Import MainGrants MainDelivery.

Local Abbreviation requests := (LinkedRequests.required raw units V providers locate relocate library marks).
Lemma headers : LibraryWords.check V library requests initial = true.
Proof. vm_compute. reflexivity. Qed.
Lemma preserved : LibraryWords.preserved V library requests initial.
Proof.
  intros base pc InList a At v m H. vm_compute in InList. destruct InList as [Eq|[]].
  injection Eq as <- <-. apply (word v m a H). unfold fixed. intros; lia.
Qed.

Theorem returning caller i origin how : DirectGrants.frame first (call_machine origin) ->
  In (LinkedRequests.Generic (TAtom "log")) (requests i) ->
  Joint.buffered_generic raw V providers library i caller origin how (TAtom "log").
Proof.
  intros Frame Used r obj key Spec Lower Key. split.
  { exact (LibraryWords.header V library requests initial headers preserved i _ Used r obj Spec Lower). }
  clear Used Lower obj.
  injection Spec as <-.
  assert (K : impl = key) by (destruct (indices i) as [->| ->]; injection Key; auto).
  subst key.
  intros site b xs m p u F thread D (Row & _ & (f & block & Fn & Block & Call) & _ & _ & _ & _ & _ & _ & _ & Cont & _ & Valid & [(_ & _ & Base & _ & Smaller & _) _] & Enter & Reg).
  unfold LibraryGeneric.only in Row. destruct (term_eqb _ _) eqn:Name; [|discriminate]. injection Row as <-.
  apply term_eqb_eq in Name. rewrite Name in Call.
  assert (Shape : site_result site = CVoid /\ site_args site = []).
  { destruct (indices i) as [->| ->]; destruct Fn as [Eq|[]]; injection Eq as <-; repeat destruct Block as [<-|Block]; try contradiction;
      repeat destruct Call as [E|Call]; try contradiction; try discriminate; injection E as A C; rewrite <- A,<- C; split; reflexivity. }
  destruct Shape as [Result Args]. rewrite Args in Enter.
  pose proof Enter as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Canon & _).
  pose proof (deliver caller (LibraryGeneric.binding_for (env (files i)) (TAtom "log") (LibraryMixed.Spec 0 8194 8193 RVoid []) impl) xs m _ u F thread D site Result eq_refl ltac:(now rewrite Base) Cont
    ltac:(rewrite Base; exact Smaller) Valid Enter Reg) as Delivered.
  unfold library_answer. cbn zeta. destruct (indices i) as [->| ->]; change (call_helper _ _ u) with (Some (empty_result u)).
  all: exists RetVoid,m; split; [exact Delivered|]; apply LinkedIR.accept_library;
    exists [],m,[],[],[],[]; split; [constructor|]; split; [intros s Bad; contradiction|]; split; [intros s Bad; contradiction|];
    split; [apply local_effect_refl|]; split; [exact Canon|]; split; [rewrite Result;reflexivity|constructor].
Qed.

(** The same logging function serves callers that use an argument buffer and
    callers that pass their arguments in registers. *)
Theorem logging : LinkedSupply.services (extra:=[]) raw units V providers locate relocate library marks root first.
Proof.
  intros i D c how _ Frame _ r Used. assert (LinkedRequests.Generic (TAtom "log") = r)
    by (destruct (indices i) as [->| ->]; vm_compute in Used |- *; tauto).
  subst r. apply returning; assumption.
Qed.
