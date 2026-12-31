(** A direct call can now enter a file that copies an imported address
    before the [[getter]] runs. Compared with [DirectBuild.finite],
    [finite] keeps the build, resolution, placement, provider, selection
    and inventory checks. It still checks every function for local
    objects, but drops the pin test. The loader must instead show that
    the imported data objects are live in the initial memory.

    The library, service and root runtime contracts stay the same, as
    do root readiness, the outside return address, stack space and stack
    mappings. The runtime grants loans only for calls that find no
    compiled destination. [DirectBuild.finite] remains available.
    Its [DirectNarrow.below] asks the runtime for honesty at entries
    reached on a lower stack under the original call rules. Here the
    runtime supplies honesty at direct overrides that the extended
    rules reach from a framed caller. The proof derives stack descent.
    Under the old check every memory satisfied [ImageExtended.globals].
    The entry facts now exclude accounts that lack live imported data.

    [supplied] also handles registered library calls and compiled
    getters. [with_leaves] lets a leaf allocate local objects if the
    loader reserves space and accounts for the initial pointers. The
    selector still refuses to suspend a caller with locals. Both rules
    exclude calls through pointers and variadic and generic providers.
    The leaf proof starts from an ordinary call frame, so it does not
    cover callers that entered through an argument packet.

    The driver counts files that pass their part of the image checks.
    Each file must pass for its image to qualify. The theorem applies
    to the whole image when every file passes and the loader and runtime
    meet the remaining premises. No measured image passes yet.

    [supplied] applies [Spine.safe] with the fast import table and the
    fixed library contract independently of the proposed proof for
    images with packet calls. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Amd64Flow Amd64File Amd64Compiled Regs Gimso SelectTerms SelectRuntime SelectImport
  SelectCrossEdge FunctionImage ImageViews SelectRep.
From Backend Require Resolution ImageBuild Ownership PacketRoot SelectReturn Placement ImageEnvironment ImageLines.
From Backend Require DirectManifest DirectSafety DirectGrants DirectBuild DirectNoLocals ImageExtended
  NativeDirect DirectCursor LibraryChoice LibrarySafety LibraryGeneric LibraryEmpty DirectGetter.
From Backend Require LocalRoot LocalOffer EntryCarry BufferedOrigin.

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
Hypothesis Fixed : ready (at_file V start) (program (files start)) first.
Hypothesis Outside : locate (SelectReturn.caller_pc (call_machine first)) = None.
Hypothesis Globals : ImageExtended.globals files V (call_memory first).
Hypothesis Small : DirectNoLocals.checked raw V providers = true.
Hypothesis Space : PacketRoot.stack_space (at_file V start) first.
Hypothesis Maps : DirectBuild.stack_contract T H first.
Hypothesis Law : DirectGrants.guarded_grants files V first locate relocate.
Let called := DirectCursor.called files locate units relocate V L start first.
Let accepts library := LibrarySafety.accepts_with raw units V providers locate relocate library (fun _ _ => true).

Section Guarded.
Hypothesis Runtime : forall i D origin site b xs m p u F thread d name j q,
  DirectGrants.frame first (call_machine origin) ->
  direct_ask (active_world V i D) (files i) origin site b xs m p u F thread d name ->
  overrides files units i name j q -> direct_route L (files i) (files j) site b q ->
  called j d (invoke b xs m u (address_of (addr (files i)) (S p))) ->
  honest (active_world V j d) (rt (files j)).

(** The driver checks every function. The runtime supplies library
    effects and getter contracts for calls that meet the entry conditions. *)
Theorem with_leaves library provide :
  (DirectNoLocals.checked raw V providers = true \/ LocalRoot.reserve files V first start) ->
  DirectManifest.providers_ok raw units V providers = true ->
  forallb (accepts library provide) (Ownership.enumerate count) = true ->
  (forall i D c, called i D c -> DirectGrants.frame first (call_machine c) -> ready (active_world V i D) (program (files i)) c ->
    DirectGetter.supply files locate relocate V i D c (provide i) /\
    LibraryChoice.grants raw locate relocate V providers library i D c (fun _ => true)) ->
  ImageExtended.safe_extended files locate units relocate V L start first.
Proof.
  intros Arena Ok Check Supply.
  assert (Laws : forall j, ImageExtended.view_laws files V j).
  { destruct Arena as [Flat|Reserve]; [exact (DirectNoLocals.laws raw V providers Flat)|exact (LocalRoot.laws files V first start Reserve)]. }
  destruct (Resolution.combined T base listing points count unit_at patches choose Resolve source Accepted H
    (DirectManifest.imports_at raw V providers) pairs Place Library) as (Good & Placed & Linked).
  assert (Returns : returns_outside (addr (files start)) first).
  { change (Amd64File.line_at (addr (files start)) (SelectReturn.caller_pc (call_machine first)) = None).
    destruct (Amd64File.line_at _ _) as [p|] eqn:At; [|reflexivity].
    destruct (proj2 Placed _ start p At) as [Hit|(j & q & Hit & _)]; unfold locate in Outside; rewrite Outside in Hit; discriminate. }
  pose proof (DirectManifest.environments raw V providers Good (fun _ => eq_refl)) as Envs.
  refine (NativeDirect.safe_by files locate units relocate V L start first (fun _ => true)
    (fun _ _ c => DirectGrants.frame first (call_machine c)) _ (fun i _ => Good i) Envs Placed Linked Space
    (fun i => proj1 (DirectBuild.on_helpers T H first (Ownership.number count i)) Maps) _
    (DirectSafety.entry raw V providers first Inventory) (conj Honest (conj (or_introl Fixed) (conj Returns (or_introl eq_refl))))
    Fixed Outside _ _ Laws Globals _ _).
  - split; [reflexivity|]. intros i _. split; intros; reflexivity.
  - intros i n b Row. change (DirectManifest.imports_at raw V providers i n = Some b) in Row.
    unfold DirectManifest.imports_at,DirectManifest.binding_at in Row. destruct (find_fn _ _); [discriminate|].
    destruct (DirectManifest.owner _ _); [|discriminate]. destruct (fast_object _ _) as [[tag x]|]; [|discriminate].
    destruct (find_fn _ _) as [[f|]|]; try discriminate. injection Row as <-. exists tag,x. now split.
  - intros i D c p _ (RuntimeAt & _ & Return & Frame) Called Ready Stack Label.
    destruct (Supply i D c Called Frame Ready) as [Get Grant].
    pose proof (proj1 (forallb_forall _ _) Check i (Ownership.full _ i)) as Test.
    unfold accepts,LibrarySafety.accepts_with in Test. fold files in Test.
    destruct (force_pieces _) as [os|] eqn:Build; [|discriminate].
    exact (LibraryChoice.start raw locate units relocate V providers library i D c (provide i) (fun _ => true) os p Get Good Linked
      Ok eq_refl Stack Grant (Services i) Envs Build Test eq_refl RuntimeAt Return
      (DirectGrants.routed_sites files V first locate relocate i D c Law Frame (proj1 (proj1 (initial_call _ _ _ Ready)))) Ready Label).
  - intros i D c _ _ _ _. exact (DirectManifest.owned_route raw units V providers locate relocate Linked Ok i D c).
  - intros i D origin site b xs m p u F thread d name j q _ Called Rows Ready Ask _ Route Frame Pick.
    destruct Arena as [Flat|Reserve].
    + apply (ImageExtended.flat_specialization files V L first (fun z f => DirectNoLocals.empty _ f
        (proj1 (forallb_forall _ _) Flat z (Ownership.full _ z)))).
      exact (DirectNoLocals.offer raw V providers Good (fun _ => eq_refl) Flat i _ origin j site b xs m u _ q Ready Rows Route (proj1 Pick)).
    + destruct Called as (log & rest & pc & _ & _ & Why).
      pose proof (LocalRoot.root files V first L start Reserve Fixed Globals) as Root.
      pose proof (proj1 (EntryCarry.carried files V locate units relocate L start first log rest i i D origin BufferedOrigin.ordinary Root Why)) as Parent.
      exact (LocalOffer.offer raw V providers Good (fun _ => eq_refl) first start i D origin site b xs m p u F thread d name j q
        Reserve Parent Ready Ask Route Frame Pick).
  - intros i D origin site b xs m p u F thread d name j q c Frame Ask Over Route Reached _.
    split; [exact (Runtime _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame Ask Over Route Reached)|].
    exact (LocalOffer.down raw V providers first i D origin site b xs m p u F thread d name Frame Ask).
Qed.

(** A program without locals needs no promise about an arena. *)
Corollary supplied library provide : DirectManifest.providers_ok raw units V providers = true ->
  forallb (accepts library provide) (Ownership.enumerate count) = true ->
  (forall i D c, called i D c -> DirectGrants.frame first (call_machine c) -> ready (active_world V i D) (program (files i)) c ->
    DirectGetter.supply files locate relocate V i D c (provide i) /\
    LibraryChoice.grants raw locate relocate V providers library i D c (fun _ => true)) ->
  ImageExtended.safe_extended files locate units relocate V L start first.
Proof. exact (with_leaves library provide (or_introl Small)). Qed.

(** If a compiled file supplies every function, no library call needs
    an effect contract. The ordinary getter check supplies each getter. *)
Corollary finite : ImageExtended.safe_extended files locate units relocate V L start first.
Proof.
  apply (supplied LibraryEmpty.empty (DirectGetter.library files V) (LibraryEmpty.providers_ok raw units V providers Providers)).
  - exact (DirectSafety.empty_checked raw units V providers locate relocate Providers Selected).
  - intros i D c _ _ _. split; [intros n Pass; now left|]. intros x _ _. split; [|discriminate].
    intros _ n sig d args _ Miss. unfold LibraryGeneric.check. rewrite Miss. discriminate.
Qed.
End Guarded.

(** The next two corollaries ask more of the runtime but mention no
    run. Their contracts cover even requests the machine never makes. *)
Hypothesis All : forall i D origin site b xs m p u F thread d name j q,
  DirectGrants.frame first (call_machine origin) ->
  direct_ask (active_world V i D) (files i) origin site b xs m p u F thread d name ->
  overrides files units i name j q -> direct_route L (files i) (files j) site b q ->
  honest (active_world V j d) (rt (files j)).
Let guarded := fun i D origin site b xs m p u F thread d name j q Frame Ask Over Route
  (_ : called j d (invoke b xs m u (address_of (addr (files i)) (S p)))) =>
  All i D origin site b xs m p u F thread d name j q Frame Ask Over Route.
Corollary supplied_all library provide : DirectManifest.providers_ok raw units V providers = true ->
  forallb (accepts library provide) (Ownership.enumerate count) = true ->
  (forall i D c, DirectGrants.frame first (call_machine c) -> ready (active_world V i D) (program (files i)) c ->
    DirectGetter.supply files locate relocate V i D c (provide i) /\
    LibraryChoice.grants raw locate relocate V providers library i D c (fun _ => true)) ->
  ImageExtended.safe_extended files locate units relocate V L start first.
Proof. intros Ok Test Supply. exact (supplied guarded library provide Ok Test (fun i D c _ => Supply i D c)). Qed.
Corollary finite_all : ImageExtended.safe_extended files locate units relocate V L start first.
Proof. exact (finite guarded). Qed.
End Builder.
