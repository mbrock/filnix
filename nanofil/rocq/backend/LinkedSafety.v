(** A Fil-C program can call a function in another file while its own
    pointers remain live. We follow one thread from its entry call until
    it stops or returns outside the image. If the image passes the checks
    and meets the contracts below, one reachable IR state justifies all
    the accesses at each instruction, including those that would fault.

    This theorem starts at a direct call. When the runtime passes an
    argument packet to the public [[fast-generic-convention|adapter]],
    [CheckedStart.safe] checks that entry against the same linked image.

    The claim excludes calls through function pointers, setjmp, functions
    returning a block of data, imported calls without a numbered signature
    and entry from inside a global initializer. Floating arithmetic is
    limited to single and double precision, so x87 long double is excluded.
    The runtimes we describe may return from a call or stop, but they never
    resume at a state saved earlier, as longjmp does.
    A library must account for callbacks during
    a call. We exclude handlers run by exit and callbacks after the entry
    returns. The checker excludes variadic functions that own local
    objects, even if they never call onward.
    A file with a variadic definition also faces restrictions on copying
    imported function addresses without calling those functions directly.
    When a file owns local objects or carries a mark, the checker requires
    the compiled targets it checks to carry marks too. A marked file
    cannot own local objects.

    We cannot yet discharge the library contract for real libc when a
    call sets errno or a second [__errno_location] call returns the
    same pointer.

    The accepted examples exercise a generic library call in [EchoControl],
    an imported data address used only as a value in [ValueControl] and
    a call to free on a live object in [LiveControl]. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm SelectTerms SelectRuntime SelectCrossEdge ImageViews SelectDriver.
From Backend Require AdapterComplete Joint ImageBuild ImageEnvironment ImageLines Ownership Resolution Placement
  DirectManifest DirectEntry DirectGrants DirectBuild DirectGetter PacketManifest NextChoice
  NativeEntry BufferedOrigin FunctionImage ImageExtended LibraryOffer PacketRoot SelectReturn
  InitialCaps SelectLocalSpace DirectProvider.

Record linked_image := {
  (** The table supplies symbol addresses for each file. *)
  symbols : ImageEnvironment.table;
  (** The loader places the image at this address. *)
  image_base : Z;
  (** Each file contributes an IR module. *)
  modules : nat -> Syntax.module;
  (** The assembler receives these lines for each file. *)
  listings : nat -> list line;
  (** Each row locates an assembly line in the image. *)
  addresses : nat -> ImageLines.rows;
  (** The image contains this many files. *)
  size : nat;
  (** Files in one link unit can share strong definitions. *)
  link_unit : nat -> nat;
  (** Relocations override the default resolution of individual symbols. *)
  relocations : nat -> list (string * Z);
  (** The loader records these spans for the placement check. *)
  spans : list Ownership.span
}.

Record routing_choices (image : linked_image) := {
  (** The decoder chooses a symbol for a target address in a file. *)
  choose : Fin.t (size image) -> Z -> option string;
  (** The provider list assigns compiled definitions to files. *)
  providers : list (name * Fin.t (size image));
  (** Each manifest identifies calls the library serves. *)
  library : Fin.t (size image) -> LibraryOffer.manifest;
  (** Each file selects the imported names it obtains through getters. *)
  provide : Fin.t (size image) -> name -> bool;
  (** A mark rules out local objects along the calls that [Joint.edges] checks from this file. *)
  marks : Fin.t (size image) -> bool
}.

Section Image.
Variable image : linked_image.
Variable choices : routing_choices image.
(** The runtime determines when an external helper returns or stops. *)
Variable runtime : ImageEnvironment.helpers.
Let T := symbols image.
Let base := image_base image.
Let source := modules image.
Let listing := listings image.
Let points := addresses image.
Let count := size image.
Local Abbreviation id := (Fin.t count).
Let selection := choose image choices.
Let unit_at := link_unit image.
Let patches := relocations image.
Let pairs := spans image.
(** V specifies the runtime as each file sees it and relates processor
    memory to IR memory. The theorem holds for any V. The user chooses
    one. Both [honest] and the loan premises refer to that choice. *)
Variable V : @views count.
Let names := providers image choices.
Let services := library image choices.
Let requested := provide image choices.
Let marked := marks image choices.
Variable start : id.
(** The first call gives the entry label, function, arguments, IR memory
    and initial processor state. *)
Variable first : function_call.

Let build := ImageBuild.check T base source listing points count.
Let compiled (ok : build = true) :=
  ImageBuild.files T base source listing points count ok selection runtime (fun _ _ => None).
Let owner := DirectManifest.owner names.
Let locate := Ownership.locate count points base.
Let units (i : id) := unit_at (Ownership.number count i).
Let relocate (i : id) := Resolution.resolve T patches (Ownership.number count i).

(** The compiler must reproduce the listing before we can use its line
    addresses to check the link, the providers and the entry state.
    [Joint.selected] requires [SelectFamilies.family_with]. Its floating
    arithmetic tests, including [SelectBinaryFloat.binary_ok], accept
    only single and double precision. *)
Definition check_image : bool :=
  match Bool.bool_dec build true with
  | right _ => false
  | left ok =>
      let raw := compiled ok in let files := NextChoice.image raw owner V in
      Resolution.check T base listing points count unit_at patches selection &&
      Placement.check T base source listing points count unit_at (Resolution.resolve T patches) pairs &&
      PacketManifest.providers_ok raw units V names locate relocate &&
      forallb (fun i => DirectEntry.check V first i (program (files i))) (Ownership.enumerate count) &&
      Joint.JointChecked raw units V names locate relocate services requested marked
  end.

Variable passed : check_image = true.
Definition accepted : build = true.
Proof.
  unfold check_image in passed. destruct (Bool.bool_dec build true) as [ok|bad]; [exact ok|discriminate].
Defined.
Let raw := compiled accepted.
Definition files := NextChoice.image raw owner V.
Let links := NextChoice.links files owner.
Let W := at_file V start.

(** All five remaining checks use the same compiled files. *)
Lemma checks : Resolution.check T base listing points count unit_at patches selection = true /\
    Placement.check T base source listing points count unit_at (Resolution.resolve T patches) pairs = true /\
    PacketManifest.providers_ok raw units V names locate relocate = true /\
    forallb (fun i => DirectEntry.check V first i (program (files i))) (Ownership.enumerate count) = true /\
    Joint.JointChecked raw units V names locate relocate services requested marked = true.
Proof.
  unfold files,raw,accepted,check_image in *. destruct (Bool.bool_dec build true); [|discriminate].
  repeat rewrite andb_true_iff in passed. tauto.
Qed.

(** The loader establishes these facts for the first call. *)
Record entry_state : Prop := {
  (** The arguments, registers, memory and registered [[root|roots]] agree at entry. Three fields of [ready] also impose laws on the representation.
      We assume the stack has backing down to the runtime limit and its extra margin. On Linux this relies on the kernel growing the stack on demand. *)
  entry_ready : SelectRuntime.ready W (program (files start)) first;
  (** The entry call's return address lies outside all the linked files. *)
  return_outside : locate (SelectReturn.caller_pc (call_machine first)) = None;
  (** Imported data whose address a file can copy without a direct call already denotes a live global object. *)
  live_globals : ImageExtended.globals files V (call_memory first);
  (** If any file uses local objects, the loader reserves their space and accounts for pointers in the initial arguments, globals and shadow memory. *)
  local_storage : Joint.locals raw V names = true -> let m := call_memory first in
    SelectLocalSpace.room (local_space (shared_world V)) m (Joint.bound raw V names first) /\
    Joint.identities raw V names m /\ InitialCaps.sources_ok (env (files start)) (call_arguments first) m
}.

(** The representation must satisfy these laws in every state it describes. *)
Record representation_laws : Prop := {
  (** In every represented heap the entry stack stays clear of objects, headers and shadow storage. *)
  separate_stack : PacketRoot.stack_space W first;
  (** If the image uses local objects, each file's view must tolerate changes to those objects. *)
  local_views : Joint.locals raw V names = true -> forall i, ImageExtended.view_laws files V i;
  (** Each checked packet call can read the function header and follow it to the public adapter and its private body. *)
  packet_targets : Joint.PacketLoad raw V names locate relocate
}.

(** A function can receive its arguments in registers or through a buffer.
    Once it enters with the right argument sources, the runtime must
    cover even those call sites in its file that never execute. The guards
    only narrow the obligation. They do not require any call to occur. *)
Definition at_entry (P : id -> footprint -> function_call -> BufferedOrigin.binding -> Prop) :=
  forall i D c how, NativeEntry.called_at files locate units relocate V links start first i D c how ->
    DirectGrants.frame first (call_machine c) ->
    BufferedOrigin.source (active_world V i D) (program (files i)) c how -> P i D c how.
Let route := Joint.choose_route raw units V names locate relocate services marked.
(** A route guard restricts the obligation to items with that kind of call. *)
Definition covers (kind : Joint.route -> Prop) := at_entry (fun i D c how =>
  forall x, In x (items (program (files i))) -> kind (route i x) ->
    Joint.grant raw units V names locate relocate services marked i D c how x).

(** The linker accounts for external helpers and the names each file imports. *)
Record link_facts : Prop := {
  (** A helper call without a local label resolves outside the image or reaches a matching getter in another file. *)
  helper_targets : FunctionImage.direct_services files locate V;
  (** Each selected [[getter]] passes the library test or agrees with a checked compiled provider. *)
  getter_targets : at_entry (fun i _ _ _ => forall n, requested i n = true ->
    DirectGetter.provided files locate relocate V i n = true)
}.

(** The runtime implements the helpers under the conditions specified by V. *)
Record runtime_contract : Prop := {
  (** External data getters agree with the inventory on the object's address and read-only status. *)
  getter_inventory : ImageEnvironment.library_sound T runtime;
  (** The runtime implements the entry file's symbol bindings, object layout, collector and helper contracts. External data lookup assumes no races, thread-local data, indirect function resolvers or changes by the dynamic loader.
      A library getter must leave memory outside the stack unchanged. This requires eager binding so the first call does not update a linker slot. *)
  entry_runtime : SelectRuntime.honest W (rt (files start));
  (** A helper without a compiled provider keeps the entry stack mapped when it returns. *)
  stack_mapping : DirectBuild.stack_contract T runtime first;
  (** Every eligible helper input meets the call and borrowing conditions that V declares. *)
  helper_loans : DirectGrants.guarded_grants files V first locate relocate;
  (** The runtime also meets the callee's contracts at ordinary entries reached by overrides, named packet calls and buffered calls. *)
  child_runtime : Joint.RuntimeAtChild raw units V names locate relocate start first;
  (** A compiled provider must satisfy [honest] with the caller's registered footprint. On a cache miss, the supplier must also show that both initialization helpers resolve outside the image and meet the call and borrowing conditions for both lenders. *)
  getters : at_entry (fun i D c _ => forall n, requested i n = true -> DirectGetter.library files V i n = false ->
    DirectProvider.contract files locate relocate V i D (BufferedOrigin.lender c));
  (** Buffered calls meet the conditions in V against the physical caller's stack, including during setup. *)
  buffered_loans : at_entry (fun i D c _ => BufferedOrigin.buffered c = true -> Joint.loans raw V names locate relocate i D c)
}.

(** We trust the library to restrict its effects to [OpenIR.E_safe].
    Its calls must respect the IR memory rules even when they call back
    into the image. We do not verify the library's implementation here. *)
Record library_contract : Prop := {
  (** The deallocation service has the promised bindings and must return or stop according to its contract. *)
  frees : covers (fun r => r = Joint.release);
  (** A library call redirected past its local stub still obeys the promised result and caller restoration rules. *)
  redirects : covers (fun r => r = Joint.redirect);
  (** A [[thunk]] or generic entry must deliver the promised result and effects. Generic calls also need the right function header. *)
  library_calls : covers (fun r => r = Joint.thunk \/ r = Joint.generic)
}.

(** [ImageExtended.safe_extended] gives the linked counterpart of the
    access guarantee in [Gimso.memory_safe]. Each reached instruction
    decodes and can step. Every call history has an explanation, and
    each explanation matches returns to their callers. During a getter
    visit the caller remains the active IR function. The active function
    reaches a state from its own entry call in which each attempted
    access uses owned storage or has permission from a [[capability]].
    Without [Gimso.preserves_outcomes] we cannot conclude that a machine
    stop matches an IR outcome or a permitted exception. *)
Theorem linked_memory_safe : entry_state -> representation_laws -> link_facts -> runtime_contract -> library_contract ->
  ImageExtended.safe_extended files locate units relocate V links start first.
Proof.
  intros [Ready Outside Globals Storage] [Space Views Packets] [Services Targets]
    [Library Honest Stack Loans Child Get Buffered] [Free Redirect Calls].
  assert (Locals : Joint.LocalRoot raw V names start first) by (intro Has; exact (conj (Views Has) (Storage Has))).
  destruct checks as (Resolve & Place & Providers & Inventory & Checked).
  refine (AdapterComplete.supplied_image T base source listing points count accepted selection runtime unit_at patches pairs V names
    services requested marked start first Resolve Place Providers Inventory Checked Library Services Honest Ready
    Outside Globals Space Stack Loans Locals Packets Child _).
  intros i D c how A Called Frame Source.
  split.
  { change (DirectGetter.supply files locate relocate V i D (BufferedOrigin.lender c) (requested i)).
    intros n N. specialize (Targets i D c how Called Frame Source n N).
    unfold DirectGetter.provided in Targets. destruct (DirectGetter.library files V i n) eqn:E.
    - left. reflexivity.
    - right. apply andb_true_iff in Targets as [Agree Check].
      exact (conj Agree (conj Check (Get i D c how Called Frame Source n N E))). }
  split; [exact (Buffered i D c how Called Frame Source)|].
  intros x X. change (Joint.grant raw units V names locate relocate services marked i D c how x).
  destruct (route i x) eqn:R.
  - unfold Joint.grant. cbn zeta. unfold route in R. now rewrite R.
  - unfold Joint.grant. cbn zeta. unfold route in R. now rewrite R.
  - exact (Calls i D c how Called Frame Source x X (or_introl R)).
  - exact (Calls i D c how Called Frame Source x X (or_intror R)).
  - exact (Redirect i D c how Called Frame Source x X R).
  - exact (Free i D c how Called Frame Source x X R).
  - unfold Joint.grant. cbn zeta. unfold route in R. now rewrite R.
Qed.
End Image.
