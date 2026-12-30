(** The call at line 22 goes to the provider. The consumer needs no
    permission to treat that call as an external runtime helper. *)
From Stdlib Require Import List Bool String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Checks Gimso SelectTerms SelectRep SelectRuntime
  SelectCrossEdge FunctionImage ImageViews SelectImportedExample ViewFiles ViewReady ViewCold
  LockHeap LockHelpers LockSites LockLinks LockReady LockRoots.
From Backend Require ImageCold ViewGetter.
Import ListNotations PublishedData.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition internal i l u := match consumer i, local_call (listing i) l, helper_form l, foreign files locate reloc i l u with
  | true, None, Ins "call" None [OPlt _], None => false | _,_,_,_ => true end.
Fixpoint safe_path (fuel : nat) i p u : Prop := match fuel with
  | O => False
  | S n => match nth_error (listing i) p with
    | Some (Label (LSym _)) => safe_path n i (S p) u
    | Some (Ins op suf args as l) => internal i l u = true /\ forall h,
      match step files locate reloc i p h l u with
      | Some (next j q _ ,v) => safe_path n j q v
      | _ => True end
    | _ => False end end.
Lemma no_helper log i p u : reached log i p u -> exists n, safe_path (S n) i p u.
Proof.
  intro Run. induction Run as [p At|log i p u name Run [n Tail] At|log i p u op suf args h j q e v Run [n Tail] At Step].
  - change (Some 5%nat = Some p) in At. injection At as <-. exists 60%nat. vm_compute. repeat constructor.
  - cbn [safe_path] in Tail. cbn [files SelectCrossEdge.code] in At. rewrite At in Tail. destruct n; [contradiction|now exists n].
  - cbn [safe_path] in Tail. cbn [files SelectCrossEdge.code] in At. rewrite At in Tail. specialize (proj2 Tail h) as Rest. rewrite Step in Rest.
    destruct n; [contradiction|now exists n].
Qed.
Theorem consumer_entry : FunctionImage.entry files locate reloc caller_world src origin.
Proof.
  split; [apply LockHelpers.runtime; intros x Bad; contradiction|]. split; [left; exact admitted|]. split; [vm_compute; reflexivity|].
  intros log j p l name u m A _ _ _ Run [-> _] At [[Local [Form Here]]|(a & _ & _ & _ & Target)].
  - destruct (no_helper _ _ _ _ Run) as [n Tail]. cbn [safe_path] in Tail.
    change (nth_error (listing src) p = Some l) in At. rewrite At in Tail.
    destruct l as [| |op suf args|]; try discriminate; try contradiction.
    destruct Tail as [Safe _]. unfold internal in Safe.
    change (local_call (listing src) (Ins op suf args) = None) in Local. rewrite Local,Form,Here in Safe. discriminate.
  - discriminate Target.
Qed.
Lemma provider_built : built (files dst).
Proof.
  split; [vm_compute; reflexivity|]. split.
  - split.
    + intros f E. apply member in E. subst f. vm_compute. reflexivity.
    + intros f pl rc bs b i E _ _ _ B I. apply member in E. subst f. destruct B as [<-|[]]. contradiction.
  - split; [apply compiled|]. pose proof (environment dst) as Env. constructor.
    + exact (environment_base _ _ _ Env).
    + exact (linked_global _ _ _ Env).
    + exact (linked_function_value _ _ _ Env).
    + intros n b flag [Copy _]. destruct (copied _ _ Copy) as [Bad _]. discriminate.
Qed.
Definition receive := cold_result files caller_world src origin point none (fun _ => false) before pair false.
Theorem offer : ImageCold.request files locate reloc views2 empty_frame src origin dst 153 key 22 before
    point none (fun _ => false) (arrays_of cold) pair false receive.
Proof.
  split; [exact (proj1 (crosses before))|]. split; [exact (proj2 (crosses before))|].
  split; [exists []; split; [exact arrived|constructor]|]. split; [exact admitted|]. split; [exact provider_built|].
  split; [apply LockHelpers.runtime; intros x Bad; contradiction|].
  split; [split; [discriminate|split; [vm_compute; reflexivity|exists (ViewFiles.addr dst 153); vm_compute; easy]]|].
  split; [split; [vm_compute; reflexivity|intros j Ne; both j; [contradiction|vm_compute; reflexivity]]|].
  split; [split; [apply Nat.ltb_lt; vm_compute; reflexivity|vm_compute; easy]|]. split.
  { do 4 (split; [vm_compute; easy|]). split; [right; vm_compute; easy|].
    intros off [<-|[<-|[<-|[<-|[]]]]]; reflexivity. }
  split; [exact (ViewGetter.binding empty_frame)|]. split; [reflexivity|].
  split; [exact (ViewGetter.provider empty_frame)|]. split; [exact accepted|].
  split; [exact (LockSites.sites empty_frame origin above 22%nat before pair false (proj1 (crosses before)) (proj2 (crosses before))
    (ViewGetter.binding empty_frame) eq_refl accepted (or_introl eq_refl))|].
  split; [left; reflexivity|]. split; [exact retained|]. split; [exact LockRoots.roots|reflexivity].
Qed.
