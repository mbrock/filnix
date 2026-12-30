(** A function reads a global from another file for the first time.
    While the [[getter]] initializes the global, the caller still needs
    the byte it saved just above the return address. We check that the
    byte, the saved registers and both return addresses survive the call. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Checks Gimso SelectTerms SelectRep SelectRuntime
  SelectCrossEdge FunctionImage ImageViews SelectImportedExample ViewFiles ViewReady ViewCold
  LockHeap LockHelpers LockSites LockReady AdapterFiles AdapterReady AdapterRun.
From Backend Require ImageOrigin ImageCold ColdVisit SelectCold LockRequest LockReturn.
Import ListNotations PublishedData.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Abbreviation execute := (replay files locate reloc).
Lemma binding : data_binding files (world_at src) src dst key pair.
Proof.
  split.
  - split; [|repeat split]. exists read_g. eexists. eexists. split; [now left|]. split; [now left|right; now left].
  - exists false. split.
    + exists LExport,16,[Zero 16]. eexists. split; [right; right; now left|]. split; reflexivity.
    + split; [reflexivity|]. vm_compute. easy.
Qed.
Lemma provider : honest (world_at dst) (ViewCold.rt dst).
Proof. apply runtime_by; [intros x X; change (x = 131408) in X; lia|reflexivity]. Qed.
Definition receive := cold_result files (world_at src) src origin point none (fun _ => false) before pair false.
Theorem offer : ImageCold.request files locate reloc (settings true) D src origin dst 153 key 42 before
    point none (fun _ => false) (arrays_of input) pair false receive.
Proof.
  split; [reflexivity|]. split; [reflexivity|].
  split; [exists []; split; [exact arrived|constructor]|]. split; [exact admitted|]. split; [exact LockRequest.provider_built|].
  split; [exact provider|].
  split; [split; [discriminate|split; [vm_compute; reflexivity|exists (ViewFiles.addr dst 153); vm_compute; easy]]|].
  split; [split; [vm_compute; reflexivity|intros j Ne; both j; [contradiction|vm_compute; reflexivity]]|].
  split; [split; [apply Nat.ltb_lt; vm_compute; reflexivity|vm_compute; easy]|]. split.
  { do 4 (split; [vm_compute; easy|]). split; [right; vm_compute; easy|].
    intros off [<-|[<-|[<-|[<-|[]]]]]; reflexivity. }
  split; [exact binding|]. split; [reflexivity|]. split.
  { intros g flag _ Row. change (Some (pair,false) = Some (g,flag)) in Row. injection Row as <- <-. split; reflexivity. }
  split; [exact accepted|]. split.
  { apply (permissions true files locate reloc D); [reflexivity|intro; reflexivity|reflexivity|intros name v [<-|[<-|[]]]; reflexivity|exact above]. }
  split; [left; reflexivity|]. split; [exact retained|]. split; [exact AdapterRun.roots|reflexivity].
Qed.
Definition after := match execute 19 [] src 42 before with Some (_,_,_,t) => t | _ => input end.
Lemma push n : execute (S n) [] src 42 before = execute n [into src 42 before dst 153] dst 153
    (push_address before (address_of (SelectCrossEdge.addr (files src)) 43)).
Proof.
  cbn [replay].
  assert (Line : nth_error (code (files src)) 42 = Some (Ins "call" None [OPlt (LSym getter)])) by reflexivity.
  assert (Call : step files locate reloc src 42 quiet (Ins "call" None [OPlt (LSym getter)]) before =
    Some (next dst 153 (Some (into src 42 before dst 153)),push_address before (address_of (SelectCrossEdge.addr (files src)) 43))) by reflexivity.
  now rewrite Line,Call.
Qed.
Theorem returned : receive after.
Proof.
  destruct (ColdVisit.visit files locate reloc (settings true) D src origin dst 42 before 153 key
    point none (fun _ => false) (arrays_of input) pair false receive offer) as (state & Visit & Start).
  set (v := push_address before (address_of (SelectCrossEdge.addr (files src)) 43)) in *.
  pose proof (LockReturn.follow _ _ _ _ _ _ _ _ _ state Visit 18 153 v [into src 42 before dst 153] Start ltac:(vm_compute; reflexivity)) as Result.
  unfold after. rewrite push. fold v.
  destruct (execute _ _ _ _ _) as [[[[log i] p] u]|]; [exact Result|contradiction].
Qed.
Theorem anchors : top before + 16 <= 131320 /\ bytes after 131408 = bytes before 131408 /\
  forall a, In a [131320;131376;131384;131392;131400] -> word_at after a = word_at before a.
Proof.
  destruct returned as (Safe & Frame & _). split; [vm_compute; easy|]. split; [exact (proj1 (Frame _ eq_refl))|].
  intros a A. apply read_at_agree. intros k K. change (0 <= k < 8) in K.
  assert (R : 131320 <= a+k < 131408) by (destruct A as [<-|[<-|[<-|[<-|[<-|[]]]]]]; lia).
  apply (SelectCold.intact_stack _ _ _ _ Safe).
  - split; [left; change (98304 <= a+k < 131408)|change (a+k < 131408)]; lia.
  - change (~ (128 <= a+k < 152)). lia.
  - change (131200 <= a+k). lia.
  - right. change (131216 <= a+k). lia.
Qed.
