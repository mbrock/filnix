(** The library reports how many bytes it returned. The [[thunk]]
    reads one cell, so any unsigned count of at least eight suffices.
    The model never allocates, so the root calls free(NULL) through
    the real deallocation thunk. *)
From Stdlib Require Import List Bool String ZArith Eqdep_dec.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64ProcedureLoop SelectTerms SelectRuntime SelectCrossEdge SelectDriver ImageViews.
From Backend Require ResolutionControl DirectGrants DirectGetter DirectManifest NextChoice Joint ImageRedirect SelectFree NativeEntry BufferedOrigin SelectGetterRun.
From Backend Require LinkedSafety LinkedStack EchoEntry EchoDeliver.
From Backend Require Import EchoFiles EchoRuntime.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition image := LinkedSafety.Build_linked_image T 0 source lines points 2 ResolutionControl.same patch [].
Definition choices := LinkedSafety.Build_routing_choices image choose providers library provide below.
Section Reply.
Variable count : option Z.
Hypothesis Enough : enough count.
Local Abbreviation runtime := (EchoFiles.runtime count).
Local Abbreviation files := (EchoFiles.files count).
Example passes : LinkedSafety.check_image image choices runtime V first = true.
Proof. vm_compute. reflexivity. Qed.
Lemma same_build : LinkedSafety.accepted image choices runtime V first passes = EchoFiles.accepted.
Proof. apply (UIP_dec bool_dec). Qed.
Example loaded : LinkedSafety.entry_state image choices runtime V root first passes.
Proof.
  constructor; unfold LinkedSafety.files; try rewrite same_build.
  - exact EchoEntry.entry.
  - vm_compute. reflexivity.
  - intros i n g flag w _ _ Bad. discriminate.
  - intro Has. vm_compute in Has. discriminate.
Qed.
Example laws : LinkedSafety.representation_laws image choices runtime V root first passes.
Proof.
  constructor; try rewrite same_build.
  - intros v m [Region _] K ro arr Heap NoneIssued x Range. split.
    + intros b r _ A. rewrite Region in A. discriminate.
    + split; [|intros (k & i & Held & _); contradiction (NoneIssued k i Held)].
      intros lw cap (b & r & a & _ & A & _). rewrite Region in A. discriminate.
  - intro Has. vm_compute in Has. discriminate.
  - intros i site sig _ j base f q Owner. discriminate.
Qed.
Local Abbreviation built := (ImageBuild.files T 0 source lines points 2 accepted choose runtime (fun _ _ => None)).
Local Abbreviation image_files := (NextChoice.image built (DirectManifest.owner providers) V).
Local Abbreviation unit_map := (fun i : Fin.t 2 => ResolutionControl.same (Ownership.number 2 i)).
Local Abbreviation loc := (Ownership.locate 2 points 0).
Local Abbreviation rel := (fun i : Fin.t 2 => Resolution.resolve T patch (Ownership.number 2 i)).
Definition route := Joint.choose_route built unit_map V providers loc rel library below.
Local Abbreviation grant := (Joint.grant built unit_map V providers loc rel library below).
Definition permitted i x := match route i x with
  | Joint.internal | Joint.release => true
  | Joint.generic => match ImageRedirect.request x with Some (n,_,_,_) => name_eqb n (TAtom "inner") | _ => false end
  | _ => false end.
Lemma scan i : forallb (permitted i) (items (program (files i))) = true.
Proof. destruct (indices i) as [->| ->]; vm_compute; reflexivity. Qed.
Lemma grants i D c how x : DirectGrants.frame first (call_machine c) -> In x (items (program (files i))) -> grant i D c how x.
Proof.
  intros Frame Member. pose proof (proj1 (forallb_forall _ _) (scan i) x Member) as Good.
  unfold permitted,route in Good. unfold Joint.grant. cbn zeta.
  destruct (Joint.choose_route _ _ _ _ _ _ _ _ _ _); try discriminate; try exact I.
  - destruct (ImageRedirect.request x) as [[[[n tag] d] args]|]; [|discriminate].
    apply term_eqb_eq in Good. subst n. destruct (BufferedOrigin.buffered c) eqn:B.
    + exact (EchoDeliver.returning count Enough D i c how Frame).
    + intros r obj key R L K. destruct (EchoDeliver.returning count Enough D i c BufferedOrigin.ordinary Frame r obj key R L K) as [H A].
      split; [exact H|]. intros site b xs m p u F thread delta Ask.
      apply A with (thread:=thread). now apply (proj2 (BufferedOrigin.generic_ask_fixed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B)).
  - exact (EchoRuntime.free count D i).
Qed.
Lemma getter i n : provide i n = true -> DirectGetter.provided image_files loc rel V i n = true.
Proof.
  intro E. unfold provide in E. apply andb_true_iff in E as [I E].
  apply term_eqb_eq in E. subst n. destruct (indices i) as [->| ->]; [|discriminate].
  vm_compute. reflexivity.
Qed.
Lemma no_loans i D : DirectGrants.names (files i) (active_world V i D) = [].
Proof. destruct (indices i) as [->| ->]; vm_compute; reflexivity. Qed.
Example linked : LinkedSafety.link_facts image choices runtime V root first passes.
Proof.
  constructor; unfold LinkedSafety.at_entry, LinkedSafety.files; try rewrite same_build.
  - exact (EchoRuntime.services count).
  - intros i D c how _ _ _. exact (getter i).
Qed.
Example supplied : LinkedSafety.runtime_contract image choices runtime V root first passes.
Proof.
  constructor; try unfold LinkedSafety.at_entry; try unfold LinkedSafety.files; try rewrite same_build.
  - exact (EchoRuntime.sound count).
  - exact (honest_at count root empty_frame).
  - exact (EchoRuntime.maps count).
  - intros i c n v m w s _ _ N. change (In n (DirectGrants.names (files i) (active_world V i empty_frame))) in N.
    rewrite no_loans in N. contradiction.
  - exact (LinkedStack.child built unit_map V providers loc rel root first (fun j d _ => honest_at count j d)).
  - intros i D c how At _ _ n _ _.
    refine (LinkedStack.getter built unit_map V providers loc rel root first i D c how
      (fun j d _ => honest_at count j d) _ At).
    intros k j q _ _ _ p u g flag _ _ _ Bad. discriminate.
  - intros i D c how _ _ _ _ n v m N. change (In n (DirectGrants.names (files i) (active_world V i D))) in N.
    rewrite no_loans in N. contradiction.
Qed.
Example external : LinkedSafety.library_contract image choices runtime V root first passes.
Proof.
  constructor; unfold LinkedSafety.covers, LinkedSafety.at_entry, LinkedSafety.files; rewrite same_build.
  - intros i D c how _ Frame _ x Member _. exact (grants i D c how x Frame Member).
  - intros i D c how _ Frame _ x Member _. exact (grants i D c how x Frame Member).
  - intros i D c how _ Frame _ x Member _. exact (grants i D c how x Frame Member).
Qed.
Example reached : NativeEntry.called_at files locate units relocate V (NextChoice.links files (DirectManifest.owner providers))
  root first root empty_frame first BufferedOrigin.ordinary /\ DirectGrants.frame first (call_machine first) /\
  BufferedOrigin.source (active_world V root empty_frame) (program (files root)) first BufferedOrigin.ordinary.
Proof.
  split; [|split; [now left|exact EchoEntry.entry]].
  exists [],[],5%nat. split; [constructor; reflexivity|]. split; [reflexivity|constructor].
Qed.
Example sites : map SelectGetterRun.external_name (items (program (files root))) = [None;Some (TAtom "leaf");None;None;None] /\
  provide root (TAtom "leaf") = true /\ DirectGetter.library files V root (TAtom "leaf") = false /\
  DirectProvider.check files locate relocate V root (TAtom "leaf") = true /\
  map (route root) (items (program (files root))) = [Joint.internal;Joint.internal;Joint.generic;Joint.release;Joint.internal] /\
  nth_error (lines O) 22 = Some (Ins "call" None [OPlt (LSym "pizlonated_leaf")]) /\
  nth_error (lines O) 29 = Some (Ins "call" None [OSym (ELit (LSym "pizlonatedFI135_inner"))]) /\
  nth_error (lines O) 37 = Some (Ins "call" None [OSym (ELit (LSym "pizlonatedFI1065_free"))]).
Proof. vm_compute. repeat split. Qed.
Example required : SelectFree.required (program (files root)).
Proof.
  do 3 (split; [reflexivity|]). split; [intros lk align data [Bad|[]]; discriminate|].
  eexists. eexists. exists (Const 0). split; [now left|]. split; [now left|].
  split; [right; right; now left|reflexivity].
Qed.
Definition checked := LinkedSafety.linked_memory_safe image choices runtime V root first passes loaded laws linked supplied external.
End Reply.
Definition safe count (Enough : 8 <= count < 2^64) := checked (Some count) Enough.
Definition abort_safe := checked None I.
