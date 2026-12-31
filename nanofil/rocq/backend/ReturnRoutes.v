(** The root reaches the variadic provider through a [[getter]]. Its
    other call and the worker's nested call use direct overrides. We
    check the routes against the same image as the machine replay. *)
From Stdlib Require Import List String ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRep SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews JointFiles JointWorld JointReplay.
From Backend Require Resolution NextChoice DirectManifest LinkedRows JointInstance JointBase ImageBuild.
Import ListNotations.
Local Open Scope string_scope.
Definition fs := files true.
Definition links := NextChoice.links fs (DirectManifest.owner providers).
Definition vsite := mkCallSite (TAtom "entry") CVoid (TAtom "v") [Arg W (Tmp (TAtom "r")); Arg L (Tmp (TAtom "value"))]
  [Call CVoid (Global (TAtom "w")) []] JRetVoid.
Definition wsite := mkCallSite (TAtom "entry") CVoid (TAtom "w") [] [] JRetVoid.
Definition lsite := mkCallSite (TAtom "entry") CVoid (TAtom "leaf") [] [] JRetVoid.
Lemma environments : LinkedRows.environments links.
Proof.
  apply NextChoice.environments; [|intro; reflexivity].
  exact (ImageBuild.sound T 0%Z source lines points 4 accepted choose (runtime true)
    (NextChoice.imports (raw true) (DirectManifest.owner providers) V) (JointBase.sound true)).
Qed.
Example packet : exists b, table (fs root) (site_name vsite) = Some b /\
  getter_route fs locate root vi 34 (site_name vsite) /\ defines_packet (fs vi) vsite /\
  generic_route links (fs root) (fs vi) vsite b 40.
Proof.
  eexists. split; [reflexivity|]. split.
  - split; [discriminate|]. split; [reflexivity|]. eexists. split; reflexivity.
  - split; [apply (NextChoice.packet _ Body.varg); [now left|reflexivity|vm_compute; reflexivity]|repeat split; reflexivity].
Qed.
Definition direct i j name site := overrides fs units i name j 5 /\
  exists b, table (fs i) (site_name site) = Some b /\ direct_route links (fs i) (fs j) site b 5.
Ltac direct_ok target :=
  split; [|eexists; split; [reflexivity|repeat split; reflexivity]];
  split; [discriminate|]; split; [reflexivity|]; split;
  [eexists; unfold weak_entry; rewrite <- !Resolution.has_spec; repeat split; reflexivity|];
  split; [apply Resolution.has_spec; vm_compute; reflexivity|]; exists target; split;
  [apply Resolution.has_spec; vm_compute; reflexivity|reflexivity].
Example worker : direct root wi "pizlonatedFI1_w" wsite.
Proof. direct_ok (impl_symbol 1 "w"). Qed.
Example leaf : direct wi li "pizlonatedFI1_leaf" lsite.
Proof. direct_ok (impl_symbol 1 "leaf"). Qed.
