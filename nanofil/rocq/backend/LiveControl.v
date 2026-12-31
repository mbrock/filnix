(** The root allocates an object after a generic library call and frees
    it before returning. The imported global stays live throughout. *)
From Stdlib Require Import List Bool String ZArith Eqdep_dec Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64ProcedureLoop SelectTerms SelectRuntime SelectCrossEdge SelectDriver ImageViews.
From Backend Require ResolutionControl DirectGrants DirectGetter DirectManifest NextChoice Joint ImageRedirect SelectFree NativeEntry BufferedOrigin SelectGetterRun.
From Backend Require LinkedSafety LinkedStack.
From Backend Require LiveEntry LiveDeliver LiveFrames.
From Backend Require Import LiveFiles LiveRuntime.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition image := LinkedSafety.Build_linked_image T 0 source lines points 2 ResolutionControl.same patch [].
Definition choices := LinkedSafety.Build_routing_choices image choose providers library provide below.
Example passes : LinkedSafety.check_image image choices runtime V first = true.
Proof. vm_compute. reflexivity. Qed.
Lemma same_build : LinkedSafety.accepted image choices runtime V first passes = LiveFiles.accepted.
Proof. apply (UIP_dec bool_dec). Qed.
Example loaded : LinkedSafety.entry_state image choices runtime V root first passes.
Proof.
  constructor; unfold LinkedSafety.files; try rewrite same_build.
  - exact LiveEntry.entry.
  - vm_compute. reflexivity.
  - intros i n g flag w _ _ Row. unfold imported_data in Row. destruct (existsb _ _); [|discriminate].
    destruct (published_entry _ _ _ Row) as (_ & -> & _). exists PublishedData.obj. repeat split.
  - intro Has. vm_compute in Has. discriminate.
Qed.
Example laws : LinkedSafety.representation_laws image choices runtime V root first passes.
Proof.
  constructor; try rewrite same_build.
  - intros v m Hist K ro arr Heap Auth x Range. pose proof (LiveLinks.plain _ _ _ _ _ Hist Heap) as Zero. split.
    + intros b r B A. pose proof (LiveLinks.range _ _ _ _ Hist A).
      split; [right; change (98304 <= x < 131408) in Range; lia|].
      split; [intros [NZ _]|intros a q (o & _ & _ & NZ & _)]; contradiction (NZ (Zero _ _ B A)).
    + split; [|intros (k & i & Held & _); contradiction (Auth k i Held)].
      intros lw cap (b & r & a & B & A & _ & NZ & _). contradiction (NZ (Zero _ _ B A)).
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
Lemma grants i D c how x : DirectGrants.frame first (call_machine c) -> In x (items (program (files i))) -> D = empty_frame -> grant i D c how x.
Proof.
  intros Frame Member Eq. pose proof (proj1 (forallb_forall _ _) (scan i) x Member) as Good.
  unfold permitted,route in Good. unfold Joint.grant. cbn zeta.
  destruct (Joint.choose_route _ _ _ _ _ _ _ _ _ _); try discriminate; try exact I.
  - destruct (ImageRedirect.request x) as [[[[n tag] d] args]|]; [|discriminate].
    apply term_eqb_eq in Good. subst n. destruct (BufferedOrigin.buffered c) eqn:B.
    + exact (LiveDeliver.returning D i c how Frame).
    + intros r obj key R L K. destruct (LiveDeliver.returning D i c BufferedOrigin.ordinary Frame r obj key R L K) as [H A].
      split; [exact H|]. intros site b xs m p u F thread delta Ask.
      apply A with (thread:=thread). now apply (proj2 (BufferedOrigin.generic_ask_fixed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B)).
  - subst D. exact (LiveRuntime.free i).
Qed.
Lemma getter i n : provide i n = true -> DirectGetter.provided image_files loc rel V i n = true.
Proof.
  intro E. unfold provide in E. apply andb_true_iff in E as [I E].
  apply term_eqb_eq in E. subst n. destruct (indices i) as [->| ->]; [|discriminate].
  vm_compute. reflexivity.
Qed.
Lemma loans i D n : In n (DirectGrants.names (files i) (active_world V i D)) -> n = "pizlonated_g" \/ n = "filc_allocate".
Proof. destruct (indices i) as [->| ->]; vm_compute; intuition. Qed.
Example linked : LinkedSafety.link_facts image choices runtime V root first passes.
Proof.
  constructor; unfold LinkedSafety.at_entry, LinkedSafety.files; try rewrite same_build.
  - exact LiveRuntime.services.
  - intros i D c how _ _ _. exact (getter i).
Qed.
Example supplied : LinkedSafety.runtime_contract image choices runtime V root first passes.
Proof.
  constructor; try unfold LinkedSafety.at_entry; try unfold LinkedSafety.files; try rewrite same_build.
  - exact LiveRuntime.sound.
  - exact (honest_at root).
  - exact LiveRuntime.maps.
  - intros i c n v m w s _ _ N. change (In n (DirectGrants.names (files i) (active_world V i empty_frame))) in N.
    intros Frame _ Hist _ _ _. apply loans in N as [->| ->]; split.
    + left; split; [reflexivity|exact (LiveLinks.warm v m Hist)].
    + discriminate.
    + now right.
    + intros _. exact Frame.
  - intros i D origin how p u j q d c A B w _ _ _ Called. destruct (LiveFrames.only _ _ _ _ Called) as [-> _]. exact (honest_at j).
  - intros i D c how _ _ _ n E Bad. unfold provide in E. apply andb_true_iff in E as [I E].
    apply term_eqb_eq in E. subst n. destruct (indices i) as [->| ->]; discriminate.
  - intros i D c how Called _ _ Buffered. destruct (LiveFrames.only _ _ _ _ Called) as [_ ->]. discriminate.
Qed.
Example external : LinkedSafety.library_contract image choices runtime V root first passes.
Proof.
  constructor; unfold LinkedSafety.covers, LinkedSafety.at_entry, LinkedSafety.files; rewrite same_build.
  all: intros i D c how Called Frame _ x Member _; exact (grants i D c how x Frame Member (proj1 (LiveFrames.only _ _ _ _ Called))).
Qed.
Example reached : NativeEntry.called_at files locate units relocate V (NextChoice.links files (DirectManifest.owner providers))
  root first root empty_frame first BufferedOrigin.ordinary /\ DirectGrants.frame first (call_machine first) /\
  BufferedOrigin.source (active_world V root empty_frame) (program (files root)) first BufferedOrigin.ordinary.
Proof.
  split; [|split; [now left|exact LiveEntry.entry]].
  exists [],[],5%nat. split; [constructor; reflexivity|]. split; [reflexivity|constructor].
Qed.
Example sites : map SelectGetterRun.external_name (items (program (files root))) = [None;Some PublishedData.key;None;None;None;None] /\
  provide root PublishedData.key = true /\ DirectGetter.library files V root PublishedData.key = true /\
  map (route root) (items (program (files root))) = [Joint.internal;Joint.internal;Joint.generic;Joint.internal;Joint.release;Joint.internal] /\
  nth_error (lines O) 22 = Some (Ins "call" None [OPlt (LSym "pizlonated_g")]) /\
  nth_error (lines O) 29 = Some (Ins "call" None [OSym (ELit (LSym "pizlonatedFI135_inner"))]) /\
  nth_error (lines O) 35 = Some (Ins "call" None [OPlt (LSym "filc_allocate")]) /\
  nth_error (lines O) 44 = Some (Ins "call" None [OSym (ELit (LSym "pizlonatedFI1065_free"))]).
Proof. vm_compute. repeat split. Qed.
Example required : SelectFree.required (program (files root)).
Proof.
  do 3 (split; [reflexivity|]). split; [intros lk align data [Bad|[]]; discriminate|].
  eexists. eexists. eexists. split; [now left|]. split; [now left|].
  split; [right; right; right; left;reflexivity|reflexivity].
Qed.
Definition safe := LinkedSafety.linked_memory_safe image choices runtime V root first passes loaded laws linked supplied external.
