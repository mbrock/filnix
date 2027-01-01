(** [supplied_image] states the safety claim we are working to prove.
    We have not proved it yet. Its conclusion concerns [NextChoice.image],
    which replaces the built files' import tables but keeps their machine
    code. [NextChoice.links] can bind a named packet call to a compiled
    provider even when [DirectManifest.lookup] has no fast entry.

    The claim covers one thread from one entry until it stops or returns
    outside the image. It covers registration with atexit, but excludes
    handlers run by exit or after main returns. It also excludes files
    that define a variadic function and copy an imported function's
    address without calling that function directly. A library contract must
    account for callbacks during the call. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Flow
  Amd64ProcedureLoop Amd64File Amd64Compiled Amd64Survives Gimso SelectTerms
  SelectRep SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews
  SelectDriver SelectFamilies Located SelectLocalSpace.
From Backend Require Resolution ImageBuild Ownership PacketRoot SelectReturn Placement ImageEnvironment ImageLines
  DirectManifest DirectGrants DirectBuild ImageExtended DirectEntry DirectGetter NativeEntry
  LibraryChoice LibraryOffer LibraryGeneric LibraryMixed DirectFrame DirectCheck
  SelectInvoke SelectFree SelectScope SelectOutsideForm ImageLocalBindings ImageRedirect
  SelectLocalInit ImageLibraryLines Dispatch PacketManifest PacketChoice NextChoice BufferedOrigin
  BufferedEvent LinkedIR History SelectLibraryLocals SelectImportRoots InitialCaps SelectBodyEntry
  SelectVariadicSave SelectVariadicRoute SelectNamedTarget ImageFold EmitObject
  SelectLibrary OpenIR Redirect DeliveryDesign DeliveryGrant LibraryFree ImageLibrary GenericMiss ColdProduce.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** The checker and the runtime consume the same decision for each
    allocated item. A compiled destination never needs a library effect. *)
From Backend Require PrivateHeap.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Inductive route := internal | compiled | thunk | generic | redirect | release | reject.

Section Image.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable units : id -> nat.
Variable V : @views count.
Variable providers : list (name * id).
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable protected_leaf : id -> bool.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let all := Ownership.enumerate count.
Definition has i := existsb (fun it => match it with
  | IFunc f => negb (SelectInvoke.no_local_objects f) | _ => false end) (program (files i)).
Definition locals := existsb has all.
(** A caller with local objects can leave them live across a call.
    The checker requires the compiled destination to carry a mark that
    excludes local objects. A marked caller passes this requirement on. *)
Definition edge i j := negb (has i || protected_leaf i) || protected_leaf j.

(** A named request identifies a global call in a source block.
    A raw call in [GenericMiss.miss] also supplies the link to the
    destination. A [[thunk]] alone need not establish a body edge. *)
Lemma named_edge i j D c site b xs m p u F thread d q :
  let A := files i in
  SelectLibrary.generic_ask (active_world V i D) (program A) (addr A) (table A) c site b xs m p u F thread d ->
  generic_route L A (files j) site b q -> ImageExtended.body_edge files L i j.
Proof.
  intros A (_ & _ & (g & block & Member & InBlock & Call) & _) [Link _].
  exists g,block,(site_name site),(callee b). split; [exact Member|]. split; [exact InBlock|].
  split; [exists (site_result site),(site_args site); now left|exact Link].
Qed.

Lemma missed_edge i p u j q D c how d child binding receive :
  GenericMiss.miss_roots files locate relocate V L extra i p u j q D c how d child binding receive ->
  ImageExtended.body_edge files L i j.
Proof.
  intros (r & site & cfg & F & ys & words & fr & Entry & _).
  destruct Entry as (_ & _ & _ & _ & _ & xs & f & symbol & sig & thread & _ & _ & _ &
    (g & block & tmp & Member & InBlock & Call) & _ & _ & _ & _ & _ & _ & _ & _ & Link & _).
  exists g,block,(site_name site),f. split; [exact Member|]. split; [exact InBlock|].
  split; [exists (site_result site),(site_args site); right; right; now exists (Tmp tmp)|exact Link].
Qed.

Lemma raw_step i p h l u : step files locate relocate i p h l u = step raw locate relocate i p h l u.
Proof. reflexivity. Qed.
(** Replacing the import tables leaves every machine execution and
    its log unchanged. Only the IR explanation of a call can change. *)
Lemma same_run start first log i p u :
  reaches files locate relocate start first log i p u <-> reaches raw locate relocate start first log i p u.
Proof.
  split; intro R; induction R; [now apply begin_at|eapply skip|eapply execute|
    now apply begin_at|eapply skip|eapply execute]; eassumption.
Qed.

(** The old library definitions install a fast table internally. None
    of these five tests reads it. We expand their file projections here
    so each right side refers to the packet image. *)
Lemma library_transport i D c how x n sig d args :
  let A := files i in let w := at_file V i in let W := active_world V i D in
  let redirect_ok := fun name tag result ys =>
    match owner name,library i name,Abi.call_signature result ys with
    | None,Some r,Some s => Z.eqb tag (LibraryMixed.signature r) && Z.eqb s tag && LibraryMixed.abi r result ys &&
      LibraryMixed.exact_entry files V providers i name r && ImageLibrary.external_fast files locate i w name tag &&
      Redirect.redirected files locate relocate i (SelectOutsideForm.target name tag) (LibraryMixed.destination r) (LibraryMixed.key name r)
    | _,_,_ => false end in
  LibraryChoice.enabled raw locate relocate V providers library i =
    match library i free_name,owner free_name with
    | Some r,None => LibraryFree.check files locate relocate i (shared_world V) r
    | _,_ => false end /\
  LibraryMixed.runtime raw V providers locate relocate library i n sig d args =
    match library i n,Abi.call_signature d args with
    | Some r,Some tag => Z.eqb sig (LibraryMixed.signature r) && Z.eqb tag sig && LibraryMixed.abi r d args &&
      LibraryMixed.exact_entry files V providers i n r && ImageLibrary.external_fast files locate i w n sig &&
      ImageLibrary.local_entry files i relocate (SelectOutsideForm.target n sig)
    | _,_ => false end /\
  Redirect.extra raw locate relocate V providers library i x =
    match ImageRedirect.request x with Some (a,b,e,ys) => redirect_ok a b e ys | None => false end /\
  (LibraryGeneric.grant (extra:=extra) raw V providers library i D c n <->
    forall r obj key, library i n = Some r -> function_lower w n = Some obj ->
    external_at (addr A) (LibraryMixed.destination r) = Some key ->
    generic_header W obj (LibraryMixed.destination r) /\
    SelectLibrary.library_imports W (program A) (addr A) (env A) (LibraryGeneric.only (env A) n r key) (OpenIR.E_roots extra) c) /\
  (DeliveryGrant.grant (extra:=extra) raw locate relocate V providers library i D c how x <->
    forall a b e ys, ImageRedirect.request x = Some (a,b,e,ys) -> redirect_ok a b e ys = true ->
    DeliveryDesign.per_entry (extra:=extra) W (addr A) (env A) (LibraryChoice.named library i a) (program A) c how).
Proof. cbv zeta. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; reflexivity. Qed.

(** The assembler can override a weak symbol. Check every matching
    strong alias in the same unit, even if the manifest names only one. *)
Definition edges i n sig j := match fast_object (shared_world V) n with
  | None => edge i j
  | Some _ => let t := SelectOutsideForm.target n sig in
    forallb (fun k => let ls := code (files k) in
      negb (negb (Fin.eqb i k) && Nat.eqb (units i) (units k) &&
        existsb (DirectCheck.strong t) ls && existsb (DirectCheck.alias ls t) ls) || edge i k) all
  end.
Definition outside md x := thunk_with true false false false md x.
Definition long_outside md x := match PacketChoice.packet_request x with
  | Some (_,SigNever _ _,_,_) => thunk_with true true false false md x
  | _ => false end.
Definition choose_route i x := let md := program (files i) in
  if LibraryChoice.enabled raw locate relocate V providers library i && fam_free md x then release else
  if outside md x then match ImageRedirect.request x with
  | None => reject
  | Some (n,sig,d,args) =>
    if PacketChoice.route raw locate units relocate V providers library i x then
      match owner n with
      | Some j => if edges i n sig j then compiled else reject
      | None => if LibraryMixed.runtime raw V providers locate relocate library i n sig d args
                then thunk else generic end
    else if Redirect.extra raw locate relocate V providers library i x then redirect else reject
  end else match PacketChoice.packet_request x with
  | Some (n,SigNever _ _,_,_) => match owner n,fast_object (shared_world V) n with
    | Some j,None => if long_outside md x && edge i j &&
        PacketChoice.route raw locate units relocate V providers library i x then compiled else reject
    | _,_ => reject end
  | _ => internal end.

(** The body word points before the argument moves. The first block
    follows those moves, frame setup and the block label. A cut in
    the adapter tail would let the driver restart with the wrong root. *)
Definition adapter_listing md ls os x := let f := fn x in let pl := lowered x in let rc := context x in
  let n := name_text (fn_name f) in
  let key := impl_symbol 0 n in let dest := impl_symbol (pl_sig pl) n in
  match Abi.public_object f, label_pc ls key, label_pc ls dest with
  | Some (Plan.GenericOnly need ws res),Some dst,Some target =>
    let tail := SelectVariadicRoute.rest key need ws res in
    let p := (dst + List.length (SelectVariadicSave.check (key ++ ".short") need) + 1)%nat in
    let body := tl (tl (tl (EmitObject.variadic_adapter key (key ++ ".body") need ws res))) in
    let next := (start os x + List.length (shim f pl rc) + List.length (rentry_lines rc (entry_plan f pl)) + 1)%nat in
    SelectInvoke.no_local_objects f && SelectNamedTarget.separate f &&
    SelectBodyEntry.body_ok f pl rc &&
    Nat.eqb target (start os x) && Nat.ltb target (List.length ls) && entry_label ls dest &&
    existsb (fun y => Nat.eqb next (start os y)) (items md) &&
    (if list_eq_dec ImageFold.line_dec (firstn (List.length body) (skipn dst ls)) body then true else false) &&
    (Nat.leb (S target) p || Nat.leb (p + List.length tail) target) &&
    forallb (fun q => negb (cuts os md q)) (seq p (List.length tail))
  | _,_,_ => false end.

Definition adapter_ok i := adapter_listing (program (files i)) (code (files i)).

Section Selection.
Variable dyn : id -> list (list (list line)) -> plan_item -> bool.
(** A pointer call needs a check at its allocated position. The default
    check refuses all such calls. A variadic adapter must enter a body
    without local objects. Each other entry must account for its locals. *)
Definition selected_by i os md x :=
  let f := fn x in
  (family_with true false md x || long_outside md x) &&
  (match action x with
   | Entry => if variadic_func f then adapter_ok i os x else
       SelectRuntime.local_target f (context x) &&
       (SelectInvoke.no_local_objects f || SelectLocalInit.locals_ok f (lowered x) (context x))
   | _ => true end) &&
  match choose_route i x with
  | reject => false
  | internal => dyn i os x || fam_silent x || Dispatch.handles md x ||
    (fam_return x && ImageLibraryLines.ordinary (emitted x)) ||
    DirectGetter.accepts (provide i) os md x ||
    (fam_call_for true md x && forallb (ImageLocalBindings.local_line (code (files i))) (emitted x))
  | _ => match resumes os md x with [] => true | _ => false end end.
(** A packet entry requires every value-only import in its file to
    denote live data. A direct call to the same name takes that name
    out of [value_only_import]. *)
Definition packet_value w md op := match op with
  | Let _ P Copy [Global n] =>
    match Abi.getter_target (Abi.module_symbols md) n, find_direct n md, find_alias n md with
    | GetExternal _, None, None => Validate.data_named md n || is_free_name n ||
        existsb (fun it => Validate.calls_global it n) md || negb (ImageGlobals.foreign_fn w n)
    | _,_,_ => true end
  | _ => true end.
Definition packet_values w md :=
  negb (existsb (fun it => match it with IFunc f => variadic_func f | _ => false end) md) ||
  forallb (fun it => match it with
    | IFunc f => forallb (fun b => forallb (packet_value w md) (b_insts b)) (fn_blocks f)
    | _ => true end) md.
(** The pointer rule can select an instruction, but only the local
    rule can certify a variadic call to a definition in this file. *)
Variable local : id -> list (list (list line)) -> plan_item -> bool.
Definition file_check_with i := let A := files i in let md := program A in
  negb (protected_leaf i && has i) && packet_values (at_file V i) md &&
  match force_pieces (module_code_allocated md) with
  | Some os => (DirectFrame.flat md (fun _ => true) ||
      (SelectScope.closed_calls md (fun _ => true) &&
       ImageLocalBindings.checked_by (local i os) md (code A) (fun _ => true))) &&
      all_in_family (selected_by i os) md
  | None => false end.
(** Every file must pass. We check the allocated plan, local bindings,
    adapter entries and continuations, including items that never run.
    [no_reject] rules out a rejected route for each of those items. *)
Definition checked_with := forallb file_check_with all.
End Selection.

Definition disabled (_ : id) (_ : list (list (list line))) (_ : plan_item) := false.
Definition file_check_by dyn := file_check_with dyn disabled.
Definition checked_by dyn := checked_with dyn disabled.
Definition selected := selected_by disabled.
Definition file_check := file_check_by disabled.
Definition JointChecked := checked_by disabled.

Lemma no_reject_by dyn local i x : checked_with dyn local = true -> In x (items (program (files i))) -> choose_route i x <> reject.
Proof.
  intros Pass Member Bad. pose proof (proj1 (forallb_forall _ _) Pass i (Ownership.full _ i)) as T.
  unfold file_check_with in T. apply andb_true_iff in T as [_ T].
  destruct (force_pieces _) as [os|]; [|discriminate]. apply andb_true_iff in T as [_ T].
  pose proof (SelectDriver.checked _ _ x T Member) as S. unfold selected_by in S.
  apply andb_true_iff in S as [_ S]. rewrite Bad in S. discriminate.
Qed.
Lemma no_reject i x : JointChecked = true -> In x (items (program (files i))) -> choose_route i x <> reject.
Proof. exact (no_reject_by disabled disabled i x). Qed.

(** If marks propagate along body edges, a marked file cannot reach
    local storage. We still have to prove that propagation from the
    checks. [supplied_image] does not ask the loader to assume it. *)
Lemma certificate_by dyn local : checked_with dyn local = true ->
  (forall i j, ImageExtended.body_edge files L i j -> protected_leaf i = true -> protected_leaf j = true) ->
  forall i, ImageExtended.needs files L i -> protected_leaf i = false.
Proof.
  intros Pass Closed i N. induction N as [i f Member Has|i j E _ IH].
  - destruct (protected_leaf i) eqn:B; [|reflexivity].
    pose proof (proj1 (forallb_forall _ _) Pass i (Ownership.full _ i)) as T.
    unfold file_check_with in T. apply andb_true_iff in T as [T _].
    assert (H : has i = true).
    { unfold has. apply existsb_exists. exists (IFunc f). split; [exact Member|].
      unfold SelectInvoke.no_local_objects. destruct (local_objects f); [contradiction|reflexivity]. }
    rewrite B,H in T. discriminate.
  - destruct (protected_leaf i) eqn:B; [|reflexivity]. rewrite (Closed i j E B) in IH. discriminate.
Qed.

Lemma certificate : JointChecked = true ->
  (forall i j, ImageExtended.body_edge files L i j -> protected_leaf i = true -> protected_leaf j = true) ->
  forall i, ImageExtended.needs files L i -> protected_leaf i = false.
Proof. exact (certificate_by disabled disabled). Qed.
Variable start_file : id.
Variable first : function_call.
(** The reserve covers the largest padded local budget of any function
    plus the distance from the root stack pointer down to the stack limit
    minus slack. A pointer below that threshold adds nothing. *)
Definition bound := let s := call_machine first in
  fold_right Z.max 0 (map (fun i => fold_right Z.max 0 (map (fun it => match it with
    | IFunc f => budget (local_objects f) | _ => 0 end) (program (files i)))) all) +
  Z.max 0 (stack s - (limit s - stack_slack)).
(** Even a private global in another file must identify global data
    when its pointer carries an object [[capability]]. *)
Definition identities m := forall i p, In p (map snd (ge_globals (env (files i)))) ->
  InitialCaps.registered_cap m (eq GlobalData) (ptr_cap p).
Definition words m xs := forall p, In (WPtr p) xs -> InitialCaps.ordinary m (ptr_cap p).
(** If any file uses locals, the loader reserves vacant space aligned
    to 16 bytes and ending at or below 2^48. Each file with locals must
    place the shared arena at or above 2^47 and keep its representation
    valid when IR locals change. The initial arguments and shadow memory
    must carry capabilities from ordinary sources. *)
Definition LocalRoot := locals = true -> let m := call_memory first in let w := shared_world V in
  (forall i, ImageExtended.view_laws files V i) /\
  room (local_space w) m bound /\ identities m /\
  InitialCaps.sources_ok (env (files start_file)) (call_arguments first) m.

(** Each of the six ways to enter a compiled body carries this account.
    Only a file that can reach local storage needs the reserve and source
    facts. The loader supplies no account for a future entry. *)
Definition account := ImageExtended.entry_account files V L first.
(** After cleanup, a caller that can reach local storage needs its saved
    rows and the sources of returned pointers. The induction must prove
    this receipt rather than assume it at the root. *)
Definition receipt_by E i D l site xs o t := let m := lc_mem l in
  LinkedIR.accepted E (env (files i)) site xs m o t /\
  History.paid (active_world V i D) m t /\ (ImageExtended.needs files L i ->
  SelectLibraryLocals.scoped (SelectImportRoots.waiting_calls l site) m t /\ identities t /\
  (forall a, InitialCaps.ordinary t (m_aux t a)) /\
  match o with Ret x => words t [x] | Rets ys => words t ys | RetVoid => True | _ => False end).
Definition receipt := receipt_by (LinkedIR.E_link_roots extra L).

(** For a checked packet call, the function header must point to the
    public adapter and its private body word must select the checked body.
    The loader must allow these reads in every represented memory. *)
Definition PacketLoad := forall i site sig, NextChoice.loader files owner locate relocate V i site sig.
(** An entry needs both a machine prefix from the root and an explanation
    of that prefix under [ImageExtended]. Neither contract below requires
    an execution to exist. *)
Let reached loader := NativeEntry.called_at_with (extra:=extra) (loader:=loader) files locate units relocate V L start_file first.
(** Both caller and child must have reached their entries. Given the
    caller's frame and a direct override, named packet call or buffered
    body call, the runtime must be honest at the child's ordinary binding. *)
Definition RuntimeAtChild_with {loader} :=
  forall i D origin how p u j q d c,
  let A := files i in let B := files j in let w := active_world V i D in
  DirectGrants.frame first (call_machine origin) -> reached loader i D origin how ->
  ((exists site b xs m F thread name, c = invoke b xs m u (address_of (addr A) (S p)) /\
    direct_ask w A origin site b xs m p u F thread d name /\ overrides files units i name j q /\
    direct_route L A B site b q) \/
   (exists site b xs m F thread r, c = invoke b xs m u (address_of (addr A) (S p)) /\
    SelectLibrary.generic_ask w (program A) (addr A) (table A) origin site b xs m p u F thread d /\
    getter_route files locate i j r (site_name site) /\ defines_packet B site /\ generic_route L A B site b q) \/
   (exists receive, BufferedEvent.buffered_call_roots (extra:=extra) files locate units V L i p u j q D origin how d c receive)) ->
  reached loader j d c BufferedOrigin.ordinary -> honest (active_world V j d) (rt B).
Definition RuntimeAtChild_roots := @RuntimeAtChild_with None.

(** A public adapter does not meet the fixed caller's entry condition.
    The generic contract uses the caller's actual argument sources. *)
Definition buffered_generic_roots i D c how n := let A := files i in let w := active_world V i D in
  forall r obj key, library i n = Some r -> function_lower w n = Some obj ->
  external_at (addr A) (LibraryMixed.destination r) = Some key ->
  generic_header w obj (LibraryMixed.destination r) /\
  forall site b xs m p u F thread d,
    BufferedOrigin.generic_ask w (program A) (addr A) (LibraryGeneric.only (env A) n r key)
      c how site b xs m p u F thread d ->
    SelectLibrary.library_answer w (addr A) (env A) (ColdProduce.leaf extra) site b xs m p u F d.

(** A generic call records the atomic frame with the delivered result.
    A fixed caller supplies its ordinary arguments. A buffered caller
    keeps the binding that describes its incoming packet. *)
Definition grant_roots i D c how x := let A := files i in let w := active_world V i D in
  match choose_route i x with
  | release => SelectFree.free_links w (addr A) (program A) (env A)
  | internal | compiled | reject => True
  | redirect => DeliveryGrant.grant (extra:=extra) raw locate relocate V providers library i D c how x
  | kind => match ImageRedirect.request x with
    | Some (n,_,_,_) => let named := LibraryChoice.named library i n in
      match kind with
      | thunk => DeliveryDesign.per_entry (extra:=extra) w (addr A) (env A) named (program A) c how
      | generic => buffered_generic_roots i D c (if BufferedOrigin.buffered c then how else BufferedOrigin.ordinary) n
      | _ => True end
    | None => True end end.

(** Setup code can call helpers before the first plan item. The loan
    scan includes those instructions and charges the physical lender. *)
Definition loans i D c := let A := files i in let w := active_world V i D in
  let lender := BufferedOrigin.lender c in let s := call_machine lender in
  forall n v m, In n (DirectGrants.names A w) ->
  Amd64File.local_call (code A) (ins0 "call" [plt n]) = None ->
  foreign files locate relocate i (ins0 "call" [plt n]) v = None ->
  represents_memory w v m -> (SelectRuntime.site s n v \/ data_getter_site w lender n v) ->
  coherent v (lock_state w (bytes v) (tls s)) -> helper_input w s n v -> valid_call w n v /\ borrows w lender n v.
(** Once the entry, frame and argument sources agree, the runtime owes
    getter contracts at the physical lender. Buffered entries also need
    helper loans there. The grants cover every item in the file, even
    when the execution never reaches that item. *)
Definition Supply_with {loader} := forall i D c how, let A := files i in
  reached loader i D c how -> DirectGrants.frame first (call_machine c) ->
  BufferedOrigin.source (active_world V i D) (program A) c how ->
  DirectGetter.supply files locate relocate V i D (BufferedOrigin.lender c) (provide i) /\
  (BufferedOrigin.buffered c = true -> loans i D c) /\
  forall x, In x (items (program A)) -> grant_roots i D c how x.
Definition Supply_roots := @Supply_with None.
End Image.

(** The owner supplies the files, link map and first call, and chooses
    the helpers, views, providers, library registrations, getter routes
    and file marks. The conclusion ranges over every execution from the
    entry and every explanation of its suspended callers. *)
Definition supplied_image_roots : Prop :=
  forall T base source listing points count
    (** The build check replays compilation and verifies the base address,
        line maps, local labels and candidate environments. *)
    (Accepted : ImageBuild.check T base source listing points count = true)
    choose H unit_at patches pairs V providers library provide protected_leaf start_file first,
  let raw := ImageBuild.files T base source listing points count Accepted choose H (fun _ _ => None) in
  let owner := DirectManifest.owner providers in
  let files := NextChoice.image raw owner V in let L := NextChoice.links files owner in
  let locate := Ownership.locate count points base in
  let units i := unit_at (Ownership.number count i) in
  let relocate i := Resolution.resolve T patches (Ownership.number count i) in
  let W := at_file V start_file in
  (** Resolution checks symbol bindings against link units and relocations.
      Placement checks the addresses of lines, including shared weak copies. *)
  Resolution.check T base listing points count unit_at patches choose = true ->
  Placement.check T base source listing points count unit_at (Resolution.resolve T patches) pairs = true ->
  (** Compiled providers must match the call signatures and the required
      prefixes of packet arguments. *)
  PacketManifest.providers_ok raw units V providers locate relocate = true ->
  (** The entry check uses the first machine state to check data names,
      origins and stack bounds for every file. *)
  forallb (fun i => DirectEntry.check V first i (program (files i))) (Ownership.enumerate count) = true ->
  JointChecked raw units V providers locate relocate library provide protected_leaf = true ->
  (** External data getters must agree with the inventory. A helper with
      no local label must resolve outside the image or reach a matching
      compiled getter. *)
  ImageEnvironment.library_sound T H -> direct_services files locate V ->
  (** The root runtime must implement its memory and helper contracts.
      The first call must agree with its machine, memory and registered
      [[root|roots]]. Its return address must lie outside the image. *)
  honest W (rt (files start_file)) -> ready W (program (files start_file)) first ->
  locate (SelectReturn.caller_pc (call_machine first)) = None ->
  (** A file can copy an imported data address before its getter runs.
      The object must already be live. In every represented state the
      root stack must stay separate from objects and their metadata. *)
  ImageExtended.globals files V (call_memory first) -> PacketRoot.stack_space W first ->
  (** Returning helpers without compiled providers must preserve the
      stack mapping. The loan scan covers even dead calls without a local
      or foreign compiled destination. Only initialization end requires
      an active initializer on the thread in RDI, pending caches outside
      reserved storage and a frame within the entry stack. Other helpers
      may receive arbitrary argument registers subject to site conditions.
      Their contracts can allow a stop or an unchanged return. *)
  DirectBuild.stack_contract T H first -> DirectGrants.guarded_grants files V first locate relocate ->
  PrivateHeap.registered extra (call_memory first) ->
  LocalRoot raw V providers start_file first -> PacketLoad raw V providers locate relocate ->
  RuntimeAtChild_roots raw units V providers locate relocate start_file first ->
  Supply_roots raw units V providers locate relocate library provide protected_leaf start_file first ->
  ImageExtended.safe_extended_roots (extra:=extra) files locate units relocate V L start_file first.
End PrivateRoots.

(** Clients with no private roots keep the original contracts. They do
    not have to prove registration for the empty list. *)
Definition RuntimeAtChild {count : nat} := @RuntimeAtChild_roots nil count.
Definition Supply {count : nat} := @Supply_roots nil count.
Definition buffered_generic {count : nat} := @buffered_generic_roots nil count.
Definition grant {count : nat} := Eval cbv beta delta [grant_roots] in @grant_roots nil count.
Definition supplied_image : Prop :=
  forall T base source listing points count
    (** The build check replays compilation and verifies the base address,
        line maps, local labels and candidate environments. *)
    (Accepted : ImageBuild.check T base source listing points count = true)
    choose H unit_at patches pairs V providers library provide protected_leaf start_file first,
  let raw := ImageBuild.files T base source listing points count Accepted choose H (fun _ _ => None) in
  let owner := DirectManifest.owner providers in
  let files := NextChoice.image raw owner V in let L := NextChoice.links files owner in
  let locate := Ownership.locate count points base in
  let units i := unit_at (Ownership.number count i) in
  let relocate i := Resolution.resolve T patches (Ownership.number count i) in
  let W := at_file V start_file in
  (** Resolution checks symbol bindings against link units and relocations.
      Placement checks the addresses of lines, including shared weak copies. *)
  Resolution.check T base listing points count unit_at patches choose = true ->
  Placement.check T base source listing points count unit_at (Resolution.resolve T patches) pairs = true ->
  (** Compiled providers must match the call signatures and the required
      prefixes of packet arguments. *)
  PacketManifest.providers_ok raw units V providers locate relocate = true ->
  (** The entry check uses the first machine state to check data names,
      origins and stack bounds for every file. *)
  forallb (fun i => DirectEntry.check V first i (program (files i))) (Ownership.enumerate count) = true ->
  JointChecked raw units V providers locate relocate library provide protected_leaf = true ->
  (** External data getters must agree with the inventory. A helper with
      no local label must resolve outside the image or reach a matching
      compiled getter. *)
  ImageEnvironment.library_sound T H -> direct_services files locate V ->
  (** The root runtime must implement its memory and helper contracts.
      The first call must agree with its machine, memory and registered
      [[root|roots]]. Its return address must lie outside the image. *)
  honest W (rt (files start_file)) -> ready W (program (files start_file)) first ->
  locate (SelectReturn.caller_pc (call_machine first)) = None ->
  (** A file can copy an imported data address before its getter runs.
      The object must already be live. In every represented state the
      root stack must stay separate from objects and their metadata. *)
  ImageExtended.globals files V (call_memory first) -> PacketRoot.stack_space W first ->
  (** Returning helpers without compiled providers must preserve the
      stack mapping. The loan scan covers even dead calls without a local
      or foreign compiled destination. Only initialization end requires
      an active initializer on the thread in RDI, pending caches outside
      reserved storage and a frame within the entry stack. Other helpers
      may receive arbitrary argument registers subject to site conditions.
      Their contracts can allow a stop or an unchanged return. *)
  DirectBuild.stack_contract T H first -> DirectGrants.guarded_grants files V first locate relocate ->
  LocalRoot raw V providers start_file first -> PacketLoad raw V providers locate relocate ->
  RuntimeAtChild raw units V providers locate relocate start_file first ->
  Supply raw units V providers locate relocate library provide protected_leaf start_file first ->
  ImageExtended.safe_extended files locate units relocate V L start_file first.
