(** The only imported copy in these files names the object whose
    getter starts at line 153. Its payload contains no relocations. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Gimso SelectRuntime FunctionImage SelectImportedExample ViewFiles
  ViewReady ViewCold LockHeap LockHelpers ImageGetterRow ImageGet.
From Backend Require ViewGetter.
Import PublishedData.
Import ListNotations.
Local Open Scope string_scope.

Example visible_getters i : visible (listing i) = true.
Proof. both i; vm_compute; reflexivity. Qed.

Theorem resolved i D n : copies_global (md i) n -> resolution files locate reloc views2 i D n.
Proof.
  intros Copy. destruct (copied i n Copy) as [-> ->]. intros u j q Hit.
  change (foreign files locate reloc src (Ins "call" None [OPlt (LSym getter)]) u = Some (j,q)) in Hit.
  rewrite (proj2 (crosses u)) in Hit. injection Hit as <- <-.
  split.
  - split; [discriminate|]. split; [vm_compute; reflexivity|]. exists (ViewFiles.addr dst 153). vm_compute. easy.
  - right. exists pair,false. split; [exact (ViewGetter.binding D)|]. split; [reflexivity|]. intros _. exact accepted.
Qed.
