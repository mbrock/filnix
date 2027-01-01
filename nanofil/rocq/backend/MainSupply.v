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
From Backend Require ImageRedirect LibraryGeneric LinkedIR LibraryMixed LinkedLoans.
From Nanofil Require Import ExternalCalls.
From Backend Require Import MainGrants MainDelivery.

Theorem returning caller i origin how : DirectGrants.frame first (call_machine origin) ->
  Joint.buffered_generic raw V providers library i caller origin how (TAtom "log").
Proof.
  intros Frame r obj key Spec Lower Key. injection Spec as <-. injection Lower as <-.
  assert (K : impl = key) by (destruct (indices i) as [->| ->]; injection Key; auto).
  subst key. split.
  { split; [vm_compute; easy|]. intros v m H.
    destruct (word v m 4112 H ltac:(unfold fixed; intros; lia)) as [A B], (word v m 4104 H ltac:(unfold fixed; intros; lia)) as [C E].
    exact (conj A (conj B (conj C E))). }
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
Definition route := Joint.choose_route raw units V providers locate relocate library marks.
Definition permitted i x := match route i x with
  | Joint.internal | Joint.compiled => true
  | Joint.generic => match ImageRedirect.request x with Some (n,_,_,_) => name_eqb n (TAtom "log") | _ => false end
  | _ => false end.
Lemma scan i : forallb (permitted i) (items (program (files i))) = true.
Proof. destruct (indices i) as [->| ->]; vm_compute; reflexivity. Qed.

(** The same logging function serves callers that use an argument buffer and
    callers that pass their arguments in registers. *)
Theorem supplied : Joint.Supply raw units V providers locate relocate library provide marks root first.
Proof.
  intros i D c how A _ Frame Source. split; [intros n Bad;discriminate|]. split.
  { intro Buffered. exact (LinkedLoans.loans raw V providers first locate relocate i D c how guarded
      (fun _ _ _ H => H) Frame Source). }
  intros x Member. pose proof (proj1 (forallb_forall _ _) (scan i) x Member) as Good.
  unfold permitted,route in Good. unfold Joint.grant_roots. cbn zeta.
  destruct (Joint.choose_route _ _ _ _ _ _ _ _ _ _); try discriminate; try exact I.
  destruct (ImageRedirect.request x) as [[[[n tag] d] args]|]; [|discriminate].
  apply term_eqb_eq in Good. subst n. destruct (BufferedOrigin.buffered c) eqn:B.
  - exact (returning D i c how Frame).
  - intros r obj key R L K. destruct (returning D i c BufferedOrigin.ordinary Frame r obj key R L K) as [Header Answer].
    split; [exact Header|]. intros site b xs m p u F thread delta Ask.
    apply Answer with (thread:=thread). now apply (proj2 (BufferedOrigin.generic_ask_fixed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B)).
Qed.
