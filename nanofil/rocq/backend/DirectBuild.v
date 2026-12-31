(** A direct call can skip the local [[thunk]] and enter the body in
    another file. We check the assembly and the provider of each imported
    function together. The proof then follows each machine execution,
    including calls that pass arguments on the stack.

    The restricted and finite proofs check that no callee allocates
    local objects or copies an unpinned import. Those checks justify
    the entry facts that [ImageExtended.safe_extended] requires.
    The unrestricted proofs cover only the calls in [safe_execution],
    so their resource contracts need not establish those facts for
    every possible entry memory.

    [library_finite] and its corollary [finite] use the fast import
    table and the fixed library contract independently of the proposed
    proof for images with packet calls. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Amd64Flow Amd64File Gimso SelectTerms SelectRuntime SelectImport
  SelectCrossEdge FunctionImage ImageViews SelectCrossEntry.
From Backend Require Resolution ImageBuild Ownership LinkedRows PacketRoot SelectReturn Placement ImageEnvironment ImageLines.
From Backend Require DirectManifest DirectSafety DirectNarrow DirectGrants ImagePolicy LibraryOffer LibrarySafety LibraryEmpty.
From Backend Require Import SelectRep.
From Backend Require StackWindow DirectGetter DirectProvider ImageEnter ImageExtended DirectUpgrade.

(** The machine checks each compiled step. For a helper outside the
    image, the runtime must keep the root stack mapped if it returns. *)
Definition stack_contract T H first := forall n u v,
  ImageEnvironment.compiled T n = false -> ImageEnvironment.answer H n u = Some v ->
  StackWindow.full first u -> StackWindow.full first v.
Lemma on_helpers T H first i : stack_contract T H first <->
  StackWindow.keeps first (ImageEnvironment.runtime T (ImageEnvironment.graft T H) i).
Proof.
  unfold stack_contract,StackWindow.keeps,ImageEnvironment.compiled,ImageEnvironment.runtime,ImageEnvironment.graft.
  cbn [call_helper ImageEnvironment.answer]. split.
  - intros Law n u v [Call|[x Bad]]; [|discriminate Bad]. revert Call. cbn [call_helper].
    specialize (Law n u v). destruct (ImageEnvironment.route T n) as [r|]; [|now apply Law].
    destruct (ImageEnvironment.provider r); [|now apply Law]. unfold ImageEnvironment.fake.
    destruct (ImageEnvironment.value r).
    + intros [= <-] _ x _. reflexivity.
    + destruct (_ =? _)%Z; [intros [= <-] M; exact M|discriminate].
  - intros Law n u v. specialize (fun Call => Law n u v (or_introl Call)). cbn [call_helper] in Law.
    destruct (ImageEnvironment.route T n) as [r|]; [|auto].
    destruct (ImageEnvironment.provider r); [discriminate|auto].
Qed.
Section Builder.
Variable T : ImageEnvironment.table.
Variable base : Z.
Variable source : nat -> Syntax.module.
Variable listing : nat -> list line.
Variable points : nat -> ImageLines.rows.
Variable count : nat.
Variable Accepted : ImageBuild.check T base source listing points count = true.
Variable choose : Fin.t count -> Z -> option string.
Variable H : ImageEnvironment.helpers.
Variable unit_at : nat -> nat.
Variable patches : nat -> list (string * Z).
Variable pairs : list Ownership.span.
Variable V : @views count.
Variable providers : list (name * Fin.t count).
Let raw := ImageBuild.files T base source listing points count Accepted choose H (fun _ _ => None).
Let files := DirectManifest.image raw V providers.
Let L := DirectManifest.lookup raw V providers.
Let locate := Ownership.locate count points base.
Let relocate i := Resolution.resolve T patches (Ownership.number count i).
Let units i := unit_at (Ownership.number count i).
Variable start : Fin.t count.
Variable first : function_call.
Hypothesis Resolve : Resolution.check T base listing points count unit_at patches choose = true.
Hypothesis Place : Placement.check T base source listing points count unit_at (Resolution.resolve T patches) pairs = true.
Hypothesis Providers : DirectManifest.check raw units V providers = true.
Hypothesis Selected : DirectSafety.checked files units V = true.
Hypothesis Inventory : DirectSafety.inventory raw V providers first = true.
Hypothesis Library : ImageEnvironment.library_sound T H.
Hypothesis Services : direct_services files locate V.
Hypothesis Honest : honest (at_file V start) (rt (files start)).
Hypothesis RootSites : image_sites files locate relocate (at_file V start) start first.
Hypothesis Fixed : ready (at_file V start) (program (files start)) first.
Hypothesis Outside : locate (SelectReturn.caller_pc (call_machine first)) = None.
Let below := DirectNarrow.below raw units V providers locate relocate start first.

Section Registered.
Variable library : Fin.t count -> LibraryOffer.manifest.
Variable scope : Fin.t count -> func -> bool.
Hypothesis Owned : DirectManifest.providers_ok raw units V providers = true.
Hypothesis Checked : LibrarySafety.checked raw units V providers locate relocate library scope = true.
Let grants sites := LibrarySafety.grants raw units V providers locate relocate start first sites library scope.

(** The loader separates the root stack from the heap. At reachable
    entries it must also keep stack arguments mapped. Each nested call
    needs space for local objects, live imported data and the runtime
    and site contracts in the callee's view. *)
Lemma library_using provide (sites : world -> Fin.t count -> function_call -> Prop)
  (use : forall w i c, sites w i c -> ImagePolicy.selected_sites files locate relocate w i c)
  (root : sites (at_file V start) start first) :
  forallb (LibrarySafety.accepts_with raw units V providers locate relocate library scope provide) (Ownership.enumerate count) = true ->
  (forall i D c, ImageEnter.called files locate units relocate V L start first i D c ->
    ImageAdmission.entry_with files sites (active_world V i D) i c -> ready (active_world V i D) (program (files i)) c ->
    DirectGetter.supply files locate relocate V i D c (provide i)) ->
  grants sites -> DirectSafety.resources_for raw units V providers locate relocate start first sites ->
  safe_execution files locate units relocate V L start first.
Proof.
  intros Check Supply Offers Resources.
  destruct (Resolution.combined T base listing points count unit_at patches choose Resolve source Accepted H
    (DirectManifest.imports_at raw V providers) pairs Place Library) as (Good & Placed & Linked).
  assert (Returns : returns_outside (addr (files start)) first).
  { change (Amd64File.line_at (addr (files start)) (SelectReturn.caller_pc (call_machine first)) = None).
    destruct (Amd64File.line_at _ _) as [p|] eqn:At; [|reflexivity].
    destruct (proj2 Placed _ start p At) as [Hit|(j & q & Hit & _)]; unfold locate in Outside; rewrite Outside in Hit; discriminate. }
  exact (LibrarySafety.supplied raw units V providers locate relocate start first sites library scope provide Supply use Good (fun _ => eq_refl)
    Placed Linked Services Owned Inventory Resources Offers (conj Honest (conj (or_introl Fixed) (conj Returns root))) Fixed Outside Check).
Qed.

Lemma library_safe_by (sites : world -> Fin.t count -> function_call -> Prop)
  (use : forall w i c, sites w i c -> ImagePolicy.selected_sites files locate relocate w i c)
  (root : sites (at_file V start) start first) :
  grants sites -> DirectSafety.resources_for raw units V providers locate relocate start first sites ->
  safe_execution files locate units relocate V L start first.
Proof.
  exact (library_using (DirectGetter.library files V) sites use root Checked (fun _ _ _ _ _ _ _ H => or_introl H)).
Qed.

(** A compiled data getter can initialize an empty cache. Only the
    checked routes of a reachable caller need the provider's runtime
    contract. The caller and provider must agree on the cache and its
    read-only bit before the first call. *)
Theorem compiled_safe :
  forallb (LibrarySafety.accepts_with raw units V providers locate relocate library scope
    (DirectGetter.provided files locate relocate V)) (Ownership.enumerate count) = true ->
  (forall i D c, ImageEnter.called files locate units relocate V L start first i D c ->
    ImageAdmission.entry_with files (image_sites files locate relocate) (active_world V i D) i c ->
    ready (active_world V i D) (program (files i)) c -> DirectProvider.contract files locate relocate V i D c) ->
  grants (image_sites files locate relocate) -> DirectSafety.resources raw units V providers locate relocate start first ->
  safe_execution files locate units relocate V L start first.
Proof.
  intros Check ProvidersOk. refine (library_using (DirectGetter.provided files locate relocate V)
    (image_sites files locate relocate) (ImagePolicy.sites files locate relocate) RootSites Check _).
  intros i D c Called Entry Ready n Test. apply Bool.orb_true_iff in Test as [Lib|Data]; [now left|right].
  apply Bool.andb_true_iff in Data as [Agree Route]. exact (conj Agree (conj Route (ProvidersOk _ _ _ Called Entry Ready))).
Qed.

Theorem library_safe : grants (image_sites files locate relocate) ->
  DirectSafety.resources raw units V providers locate relocate start first ->
  safe_execution files locate units relocate V L start first.
Proof.
  exact (library_safe_by (image_sites files locate relocate) (ImagePolicy.sites files locate relocate) RootSites).
Qed.

(** When the files allocate no local objects and need no unpublished
    imports, the caller need only supply the runtime and site contracts.
    The same stack contract covers register and stack arguments. *)
Corollary library_restricted : grants (image_sites files locate relocate) -> DirectNarrow.checked raw V providers = true ->
  PacketRoot.stack_space (at_file V start) first ->
  stack_contract T H first ->
  (forall i D c, below i D c -> honest (active_world V i D) (rt (files i))) ->
  (forall i D c, below i D c -> image_sites files locate relocate (active_world V i D) i c) ->
  ImageExtended.safe_extended files locate units relocate V L start first.
Proof.
  intros Offers Small Space Maps Runtime Sites.
  pose proof (ImageBuild.sound T base source listing points count Accepted choose H
    (DirectManifest.imports_at raw V providers) Library) as Good.
  apply (DirectUpgrade.upgrade_flat raw locate units relocate V providers start first Good Small
    (ImageExtended.ready_agreement _ _ _ Fixed)).
  apply (library_safe Offers).
  exact (DirectNarrow.resources raw units V providers locate relocate start first
    Good
    Fixed (image_sites files locate relocate) Small Space (fun i => proj1 (on_helpers T H first (Ownership.number count i)) Maps) Runtime Sites).
Qed.

(** The runtime can instead grant loans by helper name. The proof reads
    the names from the assembly and derives the permissions at the root
    and at every nested entry from the same grant. *)
Corollary library_finite : grants (ImagePolicy.selected_sites files locate relocate) -> DirectNarrow.checked raw V providers = true ->
  PacketRoot.stack_space (at_file V start) first ->
  stack_contract T H first ->
  (forall i D c, below i D c -> honest (active_world V i D) (rt (files i))) ->
  DirectGrants.guarded_grants files V first locate relocate -> ImageExtended.safe_extended files locate units relocate V L start first.
Proof.
  intros Offers Small Space Maps Runtime Law.
  pose proof (ImageBuild.sound T base source listing points count Accepted choose H
    (DirectManifest.imports_at raw V providers) Library) as Good.
  apply (DirectUpgrade.upgrade_flat raw locate units relocate V providers start first Good Small
    (ImageExtended.ready_agreement _ _ _ Fixed)).
  refine (library_safe_by (ImagePolicy.selected_sites files locate relocate) (fun _ _ _ x => x) _ Offers _).
  - apply (DirectGrants.routed_sites files V first locate relocate start (registered_frame (at_file V start)) first Law (or_introl eq_refl)).
    exact (proj1 (proj1 (initial_call _ _ _ Fixed))).
  - refine (DirectNarrow.resources raw units V providers locate relocate start first Good Fixed _ Small Space (fun i => proj1 (on_helpers T H first (Ownership.number count i)) Maps) Runtime _).
    intros i D c [(log & rest & p & _ & _ & Why) _].
    apply (DirectGrants.routed_sites files V first locate relocate i D c Law
      (proj1 (DirectGrants.frames files locate units V L start first _ _ _ _ _ _ Why))).
    exact (proj1 (DirectNarrow.explained raw units V providers locate relocate start first Good Fixed _ _ _ _ _ _ Why)).
Qed.
End Registered.

(** If another file supplies every imported function, no call needs
    a library routine. We can leave the library table empty and use
    the checks that the caller already made. *)
Let owned := LibraryEmpty.providers_ok raw units V providers Providers.
Let selected := DirectSafety.empty_checked raw units V providers locate relocate Providers Selected.
Let empty := DirectSafety.empty_grants raw units V providers locate relocate start first.
Lemma safe_by (sites : world -> Fin.t count -> function_call -> Prop)
  (use : forall w i c, sites w i c -> ImagePolicy.selected_sites files locate relocate w i c)
  (root : sites (at_file V start) start first) :
  DirectSafety.resources_for raw units V providers locate relocate start first sites ->
  safe_execution files locate units relocate V L start first.
Proof. exact (library_safe_by _ _ owned selected sites use root (empty sites)). Qed.

Theorem safe : DirectSafety.resources raw units V providers locate relocate start first ->
  safe_execution files locate units relocate V L start first.
Proof. exact (library_safe _ _ owned selected (empty _)). Qed.

Corollary restricted : DirectNarrow.checked raw V providers = true ->
  PacketRoot.stack_space (at_file V start) first ->
  stack_contract T H first ->
  (forall i D c, below i D c -> honest (active_world V i D) (rt (files i))) ->
  (forall i D c, below i D c -> image_sites files locate relocate (active_world V i D) i c) ->
  ImageExtended.safe_extended files locate units relocate V L start first.
Proof. exact (library_restricted _ _ owned selected (empty _)). Qed.

Corollary finite : DirectNarrow.checked raw V providers = true ->
  PacketRoot.stack_space (at_file V start) first ->
  stack_contract T H first ->
  (forall i D c, below i D c -> honest (active_world V i D) (rt (files i))) ->
  DirectGrants.guarded_grants files V first locate relocate -> ImageExtended.safe_extended files locate units relocate V L start first.
Proof. exact (library_finite _ _ owned selected (empty _)). Qed.
End Builder.
