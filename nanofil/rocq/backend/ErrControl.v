(** This checked image supplies a private Heap root throughout its call histories. *)
From Stdlib Require Import List Bool String ZArith Eqdep_dec Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64ProcedureLoop SelectTerms SelectRuntime SelectCrossEdge SelectDriver ImageViews.
From Backend Require ResolutionControl DirectGrants DirectGetter DirectManifest NextChoice Joint ImageRedirect SelectFree NativeEntry BufferedOrigin SelectGetterRun.
From Backend Require LinkedSafety LinkedStack AdapterComplete PrivateHeap PrivateLiteral ImageExtended.
From Backend Require ErrEntry ErrDeliver ErrFrames.
From Backend Require Import ErrFiles ErrRuntime.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition image := LinkedSafety.Build_linked_image T 0 source lines points 2 ResolutionControl.same patch [].
Definition choices := LinkedSafety.Build_routing_choices image choose providers library provide below.
Example passes : LinkedSafety.check_image image choices runtime V first = true.
Proof. vm_compute. reflexivity. Qed.
Lemma same_build : LinkedSafety.accepted image choices runtime V first passes = ErrFiles.accepted.
Proof. apply (UIP_dec bool_dec). Qed.
Example loaded : LinkedSafety.entry_state image choices runtime V root first passes.
Proof.
  constructor; unfold LinkedSafety.files; try rewrite same_build.
  - exact ErrEntry.entry.
  - vm_compute. reflexivity.
  - intros i n g flag w _ _ Row. unfold imported_data in Row. destruct (existsb _ _); [|discriminate].
    destruct (published_entry _ _ _ Row) as (_ & -> & _). exists PublishedData.obj. repeat split.
  - intro Has. vm_compute in Has. discriminate.
Qed.
Example laws : LinkedSafety.representation_laws image choices runtime V root first passes.
Proof.
  constructor; try rewrite same_build.
  - intros v m Hist K ro arr Heap Auth x Range. pose proof (ErrLinks.plain _ _ _ _ _ Hist Heap) as Zero. split.
    + intros b r B A. pose proof (ErrLinks.range _ _ _ _ Hist A).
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
Local Abbreviation grant := (Joint.grant_roots (extra:=[cell]) built unit_map V providers loc rel library below).
Definition permitted i x := match route i x with
  | Joint.internal | Joint.release => true
  | Joint.generic => match ImageRedirect.request x with Some (n,_,_,_) => name_eqb n (TAtom "inner") || name_eqb n (TAtom "location") | _ => false end
  | _ => false end.
Lemma scan i : forallb (permitted i) (items (program (files i))) = true.
Proof. destruct (indices i) as [->| ->]; vm_compute; reflexivity. Qed.
Lemma grants i D c how x : DirectGrants.frame first (call_machine c) -> In x (items (program (files i))) -> D = empty_frame -> grant i D c how x.
Proof.
  intros Frame Member Eq. pose proof (proj1 (forallb_forall _ _) (scan i) x Member) as Good.
  unfold permitted,route in Good. unfold Joint.grant_roots. cbn zeta.
  destruct (Joint.choose_route _ _ _ _ _ _ _ _ _ _); try discriminate; try exact I.
  - destruct (ImageRedirect.request x) as [[[[n tag] d] args]|]; [|discriminate].
    assert (Named : exists get, n = ErrDeliver.service get).
    { apply orb_true_iff in Good as [A|A]; apply term_eqb_eq in A; [now exists false|now exists true]. }
    destruct Named as [get ->]. subst D. destruct (BufferedOrigin.buffered c) eqn:B.
    + exact (ErrDeliver.returning get i c how Frame).
    + intros r obj key R L K. destruct (ErrDeliver.returning get i c BufferedOrigin.ordinary Frame r obj key R L K) as [H A].
      split; [exact H|]. intros site b xs m p u F thread delta Ask.
      apply A with (thread:=thread). now apply (proj2 (BufferedOrigin.generic_ask_fixed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B)).
  - subst D. exact (ErrRuntime.free i).
Qed.
Lemma loans i D n : In n (DirectGrants.names (files i) (active_world V i D)) -> n = "pizlonated_g" \/ n = "filc_allocate".
Proof. destruct (indices i) as [->| ->]; vm_compute; intuition. Qed.

Example registered : PrivateHeap.registered [cell] (call_memory first).
Proof.
  apply (proj2 (PrivateLiteral.heap_only [cell] (call_memory first) ltac:(intros p [<-|[]]; now exists slot))).
  intros p [<-|[]]. exists slot,live. repeat split.
Qed.

Example children : Joint.RuntimeAtChild_roots (extra:=[cell]) built unit_map V providers loc rel root first.
Proof.
  intros i D origin how p u j q d c A B w _ _ _ Called.
  destruct (ErrFrames.only _ _ _ _ Called) as [-> _]. exact (honest_at j).
Qed.

Example supplied : Joint.Supply_roots (extra:=[cell]) built unit_map V providers loc rel library provide below root first.
Proof.
  intros i D c how A Called Frame Source. destruct (ErrFrames.only _ _ _ _ Called) as [D0 C0].
  split.
  - intros n Row. unfold provide in Row. apply andb_true_iff in Row as [I E].
    apply term_eqb_eq in E. subst n. destruct (indices i) as [->| ->]; [left;reflexivity|discriminate].
  - split; [rewrite C0; discriminate|]. intros x X. exact (grants i D c how x Frame X D0).
Qed.

Example safe : ImageExtended.safe_extended_roots (extra:=[cell]) image_files loc unit_map rel V (NextChoice.links image_files (DirectManifest.owner providers)) root first.
Proof.
  pose proof (LinkedSafety.checks image choices runtime V root first passes) as Checks. rewrite same_build in Checks.
  destruct Checks as (Resolve & Place & Providers & Inventory & Checked).
  destruct loaded as [Ready Outside Globals Storage]. unfold LinkedSafety.files in Globals. rewrite same_build in Globals.
  destruct laws as [Space Views Packets]. rewrite same_build in Packets.
  refine (AdapterComplete.supplied_image_roots (extra:=[cell]) T 0 source lines points 2%nat accepted choose runtime ResolutionControl.same patch [] V providers
    library provide below root first _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
  - exact Resolve.
  - exact Place.
  - exact Providers.
  - exact Inventory.
  - exact Checked.
  - exact ErrRuntime.sound.
  - exact ErrRuntime.services.
  - exact (honest_at root).
  - exact ErrEntry.entry.
  - exact Outside.
  - exact Globals.
  - exact Space.
  - exact ErrRuntime.maps.
  - intros i c n v m w s _ _ N. change (In n (DirectGrants.names (files i) (active_world V i empty_frame))) in N.
    intros Frame _ Hist _ _ _. apply loans in N as [->| ->]; split.
    + left; split; [reflexivity|exact (ErrLinks.warm v m Hist)].
    + discriminate.
    + now right.
    + intros _. exact Frame.
  - exact registered.
  - intro Has. vm_compute in Has. discriminate.
  - exact Packets.
  - exact children.
  - exact supplied.
Qed.
