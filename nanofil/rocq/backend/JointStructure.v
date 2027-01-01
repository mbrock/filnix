(** The compiler can justify a branch without knowing where the linker
    will put the file. A call to another file needs more evidence. We
    separate the checks on the function bodies from the checks on how
    the linked program enters a function and resumes its caller. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Validate.
From Nanofil Require Steps.
From Backend Require Import Asm Plan Regs SelectCrossEdge ImageViews SelectDriver SelectFamilies SelectInvoke.
From Backend Require AdapterListing Amd64StaticUsesLines ImageLocalBindings SelectCallee SelectLayout SelectNamedTarget.
From Backend Require DirectGetter DirectManifest Dispatch Joint JointItems LibraryEmpty LibraryOffer
  NextChoice PacketChoice ScalarInventory SelectLocalBudget SelectObligations ServiceImageJoin WeakTarget.
From Backend Require Amd64AuditCompiler Amd64EncodeLabels DirectFrame Encode GetterSource Gimso
  ImageEnvironment SelectGetterLink SelectPlain SelectRetains SelectScope SelectValidated.
From Backend Require SelectGetterConverse SelectGetterForm SelectGetterItems SelectGetterRun SelectGetterSymbols WeakFile.
From Backend Require SelectCall SelectImportLane SelectLibrarySite SelectLibrarySpan SelectOutsideForm.
Import ListNotations.

(** The file checker accepts both forms of a signature in one test.
    The linker separates them because a long signature needs a packet
    entry. A numeric signature that passes the first test also passes
    the simpler numeric check. *)
Local Lemma split_thunk md x : thunk_with true true false false md x = true ->
  Joint.outside md x = true \/ Joint.long_outside md x = true.
Proof.
  intro Pass. unfold Joint.long_outside,PacketChoice.packet_request.
  unfold Joint.outside,thunk_with in *.
  destruct (action x) as [| |ord eb off op| |]; try discriminate.
  destruct (decode_named (unmark op)) as [[[[idx d] [|n [sig|]]] args]|]; try discriminate.
  - left. destruct (nth_error _ _) as [b|]; [|discriminate].
    destruct (Abi.call_signature _ _); [|exact Pass].
    destruct (Amd64Compiled.force_pieces (Regs.module_code_allocated md)); [|exact Pass].
    rewrite !andb_true_iff in Pass |- *. intuition reflexivity.
  - now right.
Qed.

Lemma common md x : In x (items md) ->
  (family_with true false md x || Joint.long_outside md x = true <-> family_with true true md x = true).
Proof.
  intro Member. split; [now apply JointItems.extend_family|].
  unfold family_with. fold (Joint.outside md x).
  destruct (thunk_with true true false false md x) eqn:T.
  - destruct (split_thunk _ _ T) as [->| ->]; rewrite !orb_true_r; reflexivity.
  - destruct (Joint.outside md x); [rewrite !orb_true_r; reflexivity|]. intro H. now rewrite H.
Qed.

(** A selected scalar call names the label just before the callee's
    prologue. Both entry paths have at least one instruction after
    that label, since the prologue starts by saving RBP. The compiler
    routes weak definitions through a different kind of call. *)
Theorem binding md ls x locals : valid md = Some true -> Gimso.compiles_to_amd64 md ls ->
  In x (items md) -> fam_call_for locals md x = true -> ScalarInventory.binding ls x = true.
Proof.
  intros Valid Compiled Member Call.
  pose proof (WeakTarget.nonweak _ _ _ Valid Compiled Member) as Strong.
  destruct Compiled as (out & Built & -> & Unique).
  unfold fam_call_for in Call. unfold ScalarInventory.binding,ScalarInventory.target in *.
  destruct (action x) as [| |j eb off op| |]; try discriminate.
  destruct (decode_scalar op) as [[[[[idx d] n] sig] args]|]; [|discriminate].
  destruct (nth_error _ _) as [b|]; [|discriminate]. apply andb_true_iff in Call as [_ Target].
  destruct (target_spec _ _ _ _ _ _ Target) as (g & pl & rc & Find & Plain & _ & _ & Low & C & _ & _ & Label & _).
  destruct (In_nth_error _ _ (Steps.find_direct_in _ _ _ Find)) as [i At].
  destruct (SelectLayout.emitted_listing _ _ _ _ Built At Plain) as (p & r & P & R & Listed).
  rewrite Low in P. injection P as <-. rewrite C in R. injection R as <-.
  rewrite <- Label in Strong |- *. set (ls := Amd64AuditCompiler.output_lines out) in *.
  set (name := SelectCallee.body_label g pl rc).
  set (ep := Amd64Survives.entry_plan g pl).
  assert (Here : exists k, Amd64ProcedureLoop.label_pc ls name = Some k /\ (k < List.length ls)%nat).
  { exists (start out (Item i g pl rc (if Regs.has_private_entry ep then PrivateEntry else Entry))).
    split.
    - unfold name,SelectCallee.body_label. fold ep. destruct (Regs.has_private_entry ep) eqn:Private;
        [now apply private_target|now apply SelectCallee.public_target].
    - destruct Listed as [tail File]. unfold ls. rewrite File. unfold SelectLayout.head.
      change (Amd64StaticUsesLines.allocated_head g pl rc) with
        (Amd64StaticUsesLines.symbol_lines ep (Regs.rc_cx rc) ++ shim g pl rc ++ Regs.rentry_lines rc ep)%list.
      assert (Pos : (0 < List.length (Regs.rentry_lines rc ep))%nat) by apply Nat.lt_0_succ.
      destruct (Regs.has_private_entry ep); cbn [start index fn lowered context action]; fold ep; rewrite !length_app; lia. }
  destruct Here as (k & PC & Bound). cbn [ImageLocalBindings.local_line Layout.ins0 Layout.sym].
  rewrite String.eqb_refl,PC,(proj2 (Nat.ltb_lt _ _) Bound),andb_true_l,negb_true_iff,
    <- Bool.not_true_iff_false,existsb_exists.
  intros (l & Hit & Weak). unfold ImageLocalBindings.weak in Weak.
  destruct l as [| | |dir]; try discriminate. destruct dir; try discriminate.
  destruct s; try discriminate.
  apply String.eqb_eq in Weak. subst. exact (Strong _ eq_refl Hit).
Qed.

(** Only local variadic calls still need the linker to check an adapter. *)
Lemma inventory md ls local : valid md = Some true -> Gimso.compiles_to_amd64 md ls ->
  (ScalarInventory.checked_by local md ls (fun _ => true) = true <->
   forall x, In x (items md) -> fam_variadic md x = true -> local x = true).
Proof.
  intros Valid Built. unfold ScalarInventory.checked_by. rewrite forallb_forall.
  split; intros All x Member; specialize (All x Member); cbn [negb orb] in *;
    rewrite andb_true_iff, !orb_true_iff, !negb_true_iff in *.
  - intuition congruence.
  - split; [destruct (fam_variadic md x); intuition|].
    rewrite <- fam_call_false. destruct (fam_call_for false md x) eqn:Call; [right|now left].
    exact (binding _ _ _ _ Valid Built Member Call).
Qed.

(** A call to an entry symbol can leave the file. A call through a
    pointer, an imported [[getter]] or a return through the data helper also
    needs a routing rule. We can identify these sites in the plan
    before the linker assigns an address to any of them. *)
Definition needs_route x := match PacketChoice.packet_request x with
  | Some _ => true
  | None => match action x with
    | Instruction _ _ _ (EPlain _ (PAbi [AOrigin; AGetter (GetExternal _) _]))
    | Instruction _ _ _ (EPlain _ (PAbi (AOrigin :: AReserveResult _ :: ADispatch _ _ _ _ _ _ _ _ _ :: _))) => true
    | Terminator _ eb => match eb_jump eb with EJumpPlain (PReturnData _) => true | _ => false end
    | _ => false end end.

Local Lemma no_request md x : needs_route x = false ->
  PacketChoice.packet_request x = None /\ forall b e f v, thunk_with b e f v md x = false.
Proof.
  unfold needs_route. destruct (PacketChoice.packet_request x) eqn:R; [discriminate|].
  intros _. split; [reflexivity|]. intros b e f v. unfold PacketChoice.packet_request in R. unfold thunk_with.
  destruct (action x) as [| |j eb k op| |]; try reflexivity.
  destruct (decode_named (unmark op)) as [[[[idx d] [|n sig]] args]|]; discriminate || reflexivity.
Qed.

(** A local getter stays in the file, just like a direct scalar call.
    Neither case needs a provider from another file. *)
Local Lemma independent md x : needs_route x = false -> family_with true true md x = true ->
  fam_silent x = false -> Dispatch.handles md x = false ->
  fam_return x = true \/ fam_call_for true md x = true \/
  (SelectGetterForm.fam_get md x = true /\ SelectGetterRun.external_name x = None).
Proof.
  intro Local. destruct (no_request md x Local) as [R T]. unfold needs_route in Local. rewrite R in Local.
  assert (Calls : fam_fast md x = false /\ fam_dynamic_for true md x = false /\
    SelectGetterRun.external_name x = None /\ fam_data x = false).
  { unfold fam_fast,fast_at,fam_dynamic_for,SelectDynamicForm.admits,SelectGetterRun.external_name,fam_data.
    destruct (action x) as [| |j eb k op|j eb|]; try solve [repeat split].
    - destruct op as [idx [inst|acts]|]; try solve [repeat split].
      destruct acts as [|a tail]; [repeat split|]. destruct a; try solve [repeat split].
      destruct tail as [|a tail]; [repeat split|]. destruct a; try solve [repeat split].
      + destruct r; try solve [repeat split].
        destruct tail as [|a tail]; [repeat split|]. destruct a; discriminate || now repeat split.
      + destruct g,tail; discriminate || now repeat split.
    - destruct (eb_jump eb) as [p| |]; try solve [repeat split]. destruct p; discriminate || now repeat split. }
  destruct Calls as (Fast & Dynamic & Get & Data).
  unfold family_with,fam_free,thunk_family,thunk_for. rewrite !T,Fast,Dynamic,Data.
  intros Family Silent Plain. unfold Dispatch.handles,Dispatch.plain in Plain. cbn [existsb] in Plain.
  rewrite !orb_false_iff in Plain. repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat match goal with H : ?t = false |- _ => rewrite H in Family end.
  rewrite !orb_false_r,orb_false_l,!orb_true_iff in Family. tauto.
Qed.

(** A local variadic call prevents the file from passing the shortcut
    for files without local calls. The original block contains the call,
    and its name resolves to a definition in this very module. *)
Lemma variadic_call md x : In x (items md) -> fam_variadic md x = true ->
  DirectFrame.flat md (fun _ => true) = false.
Proof.
  intros X Call. rewrite <- ordinary_variadic in Call. unfold thunk_with in Call.
  destruct (action x) as [| |j eb off op| |]; try discriminate.
  destruct (decode_named (unmark op)) as [[[[idx d] [|n tag]] args]|]; try discriminate.
  destruct (nth_error _ _) as [b|] eqn:B; [|discriminate].
  apply andb_true_iff in Call as [_ Call]. rewrite !andb_true_iff in Call.
  destruct Call as [[[_ Src] _] Target].
  destruct tag,d; try discriminate. unfold SelectNamedTarget.accepts in Target.
  destruct (Semantics.find_direct n md) as [[g|]|] eqn:Found; try discriminate.
  destruct (source_spec _ _ _ _ Src) as (rest & Eq & _).
  apply Bool.not_true_iff_false. intro Flat.
  assert (Out : SelectScope.outgoing md (fun _ => false) (fn x)).
  { intros block inst Hit I.
    pose proof (nth_error_In _ _ (proj1 (SelectWindows.item_facts _ _ X))) as Member.
    pose proof (proj1 (forallb_forall _ _) Flat _ Member) as All.
    exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) All _ Hit) _ I). }
  refine (Bool.diff_false_true (SelectScope.direct _ _ _ _ _ _ _ _ Out (nth_error_In _ _ B) _ Found)).
  unfold SelectDirect.call_suffix in Eq.
  apply (LibraryEmpty.suffix _ (SelectAccessSource.preceding (firstn off (eb_insts eb)))).
  rewrite Eq. now left.
Qed.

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
Variable dyn : id -> list (list (list line)) -> plan_item -> bool.
Variable local : id -> list (list (list line)) -> plan_item -> bool.
Section Unit.
Variable i : id.
Variable os : list (list (list line)).
Let choose := Joint.choose_route raw units V providers locate relocate library protected_leaf i.
Let selected := Joint.selected_by raw units V providers locate relocate library provide protected_leaf dyn i os.
Let listing := code (raw i).
Let md := program (raw i).

(** The emitter places each variadic adapter after the function body.
    The entry rule still excludes functions that allocate local objects. *)
Definition adapter x := action x = Entry -> variadic_func (fn x) = true ->
  no_local_objects (fn x) = true.

(** The restriction on variadic functions concerns the objects that
    their IR declares. We can check it before allocating registers or
    choosing any of the files that will supply imported functions. *)
Definition variadic_locals (m : Syntax.module) := forall f, In (IFunc f) m ->
  variadic_func f = true -> local_objects f = [].

Local Lemma adapters : all_in_family (family_with true true) md = true ->
  ((forall x, In x (items md) -> adapter x) <-> variadic_locals md).
Proof.
  intro All. split.
  - intros Check f Member Var. destruct (In_nth_error _ _ Member) as [j At].
    rewrite <- SelectScope.all_functions in All.
    destruct (SelectScope.selected_piece _ _ _ _ _ All At eq_refl) as (xs & Piece & _).
    cbn [items_of] in Piece. destruct (setjmp_func f) eqn:Plain; [discriminate|].
    destruct (Abi.lower_function _ _) as [pl|] eqn:Low; [|discriminate].
    destruct (Amd64StaticUsesLines.allocated_context _ _ _) as [rc|] eqn:Ctx; [|discriminate].
    assert (Here : In (Item j f pl rc Entry) (items md)).
    { apply item_origin. exists j,f,pl,rc. repeat split; try assumption. now left. }
    specialize (Check _ Here eq_refl Var). cbn [fn] in Check. unfold no_local_objects in Check.
    destruct (local_objects f); [reflexivity|discriminate].
  - intros Empty x X _ Var. unfold no_local_objects.
    now rewrite (Empty _ (nth_error_In _ _ (proj1 (SelectWindows.item_facts _ _ X))) Var).
Qed.

(** A request that stays in the file needs a call rule or a provider
    for the address it fetches. For an outgoing request, the choice
    of a destination suffices. The compiler settles where to resume. *)
Definition route x := match choose x with
  | Joint.reject => False
  | Joint.internal => dyn i os x = true \/
      match SelectGetterRun.external_name x with Some n => provide i n = true | None => False end
  | _ => True end.

(** None of the ordinary instruction rules can take the place of a
    call rule. A call through the public entry also cannot use the
    rule for calling a local implementation, even inside a copy filter. *)
Local Lemma routed x : needs_route x = true -> family_with true true md x = true ->
  fam_silent x = false /\ Dispatch.handles md x = false /\ fam_return x = false /\
  fam_call_for true md x = false /\
  SelectGetterForm.fam_get md x = match SelectGetterRun.external_name x with Some _ => true | None => false end.
Proof.
  destruct x as [ord f pl rc a]. unfold needs_route,PacketChoice.packet_request. cbn [action].
  destruct a as [| |j eb off op|j [l phis ops jump]|]; try discriminate.
  - destruct (decode_named (unmark op)) as [[[[idx d] [|n sig]] args]|] eqn:Dec.
    2: { intros _ _. destruct op as [k [inst|[|h tail]]|]; try discriminate.
         destruct h; try discriminate; try solve [destruct j; repeat split].
         cbn [unmark] in Dec. pose proof (named_spec _ _ _ _ _ Dec) as Shape.
         injection Shape as -> ->. destruct j; repeat split; unfold fam_call_for,decode_scalar; cbn [action]; now rewrite Dec. }
    all: destruct op as [k [inst|[|h tail]]|]; try discriminate;
      destruct h; try discriminate; destruct tail as [|h tail]; try discriminate;
      destruct h; try discriminate.
    all: try solve [destruct tail as [|h tail]; [discriminate|]; destruct h; try discriminate;
      destruct r,j; repeat split].
    all: destruct g,tail; try discriminate; intros _ Family; destruct j; repeat split;
      (eapply SelectGetterConverse.only_getter; [reflexivity|exact Family]).
  - cbn [eb_jump]. destruct jump as [p| |]; try discriminate. destruct p; try discriminate.
    intros _ _. destruct j; repeat split.
Qed.

Section Compiled.
Hypothesis Valid : valid md = Some true.
Hypothesis Built : Amd64Compiled.force_pieces (Regs.module_code_allocated md) = Some os.
Hypothesis Same : listing = Amd64AuditCompiler.output_lines os.
Hypothesis Unique : Amd64Labels.unique_labels (Amd64AuditCompiler.output_lines os) = true.
Context {T H k ge rt} (Table : ImageEnvironment.candidate T H k md = Some (ge,rt)).

(** An external [[thunk]] runs through to its exit before the caller
    resumes. Its label cannot also enter a local function. The same
    argument applies when the signature takes more than one word. *)
Local Lemma external_resume borrowed extended builtin x :
  thunk_with borrowed extended builtin false md x = true -> resumes os md x = [].
Proof.
  unfold thunk_with. destruct (action x) as [| |ord eb off op| |] eqn:Act; try discriminate.
  destruct (decode_named (unmark op)) as [[[[idx d] [|n tag]] args]|] eqn:Dec; try discriminate.
  destruct (nth_error _ _) as [b|]; [|discriminate].
  rewrite !andb_true_iff. intros [_ [_ Test]].
  apply named_spec in Dec. pose proof (proj1 (unmark_spec op (context x) (eb_label eb))) as Lines.
  rewrite Dec in Lines.
  assert (Code : emitted x = (SelectCall.direct_lines (context x) false (Abi.fast_args args)
    (SelectLibrarySpan.symbol_for n tag) ++ rfast_result (context x) Registers (SelectImportLane.channels_of d))%list).
  { unfold emitted. rewrite Act,Lines. unfold named_op.
    cbn [reinst_lines rpinst_lines flat_map raction_lines app]. now rewrite app_nil_r. }
  rewrite Built in Test. destruct tag as [sig|r argc].
  - destruct (Abi.call_signature _ _) as [actual|]; [|discriminate].
    rewrite !andb_true_iff in Test. destruct Test as [[_ Span] _].
    destruct (SelectOutsideForm.thunk_spec _ _ _ _ _ Span) as (_ & entry & exit & Label & Quiet & _).
    exact (SelectLibrarySite.outside_only _ _ _ _ _ _ _ _ Label Quiet Code).
  - rewrite andb_true_iff in Test. destruct Test as [_ Long].
    destruct (SelectLibrarySpan.long_spec _ _ _ _ _ _ _ _ Long) as (_ & _ & _ & _ & _ & entry & Label & Quiet).
    exact (SelectLibrarySite.outside_only _ _ _ _ _ _ _ _ Label Quiet Code).
Qed.

Local Lemma outside_resume x : choose x <> Joint.internal -> choose x <> Joint.reject -> resumes os md x = [].
Proof.
  unfold choose,Joint.choose_route. cbn [NextChoice.image program]. fold md.
  destruct (_ && _) eqn:Free; [intros; exact (external_resume _ _ _ _ (proj2 (andb_prop _ _ Free)))|].
  destruct (Joint.outside md x) eqn:Out; [intros; exact (external_resume _ _ _ _ Out)|].
  destruct (PacketChoice.packet_request x) as [[[[n [|r argc]] d] args]|] eqn:Req; try congruence.
  destruct (DirectManifest.owner providers n), (SelectRuntime.fast_object (shared_world V) n); try congruence.
  destruct (Joint.long_outside md x) eqn:Long.
  - unfold Joint.long_outside in Long. rewrite Req in Long. intros. exact (external_resume _ _ _ _ Long).
  - intros _ Reject. now elim Reject.
Qed.

(** A call through the linkage table can name a weak definition in
    the same file. The image table rules out that case for a copied
    import. The remaining question is who supplies the address. *)
Local Lemma getter x : In x (items md) ->
  (DirectGetter.accepts (provide i) os md x = true <-> SelectGetterForm.fam_get md x = true /\
    match SelectGetterRun.external_name x with Some n => provide i n = true | None => True end).
Proof.
  intro Member. unfold DirectGetter.accepts. rewrite (WeakFile.visible _ _ Built),andb_true_r,andb_true_iff.
  destruct (SelectGetterRun.external_name x) as [n|] eqn:Name; [|tauto].
  rewrite andb_true_iff. split; [tauto|]. intros [Selected Supplied].
  split; [exact Selected|]. split; [|exact Supplied].
  destruct (SelectGetterForm.getter_shape _ _ Selected) as (j & eb & off & idx & y & d & remote & Act & _).
  unfold SelectGetterRun.external_name in Name. rewrite Act in Name. destruct remote; [|discriminate].
  injection Name as ->.
  pose proof (proj1 (proj1 (SelectGetterSymbols.enumerated _ _ _ _ _ _ _ _ _ Valid Built Member Act) Selected)) as Link.
  apply (SelectObligations.enumerated Built) in Member as
    (ord & f & pl & rc & code & a & At & _ & Low & _ & _ & _ & -> & Need).
  cbn [action] in Act. subst a.
  destruct Need as [Eq|[[_ Eq]|(u & block & Block & [[_ Eq]|[(pos & op & Op & Eq)|Eq]])]]; try discriminate.
  injection Eq as <- <- <- <-.
  destruct (SelectGetterItems.source_copy _ _ _ _ _ _ _ _ _ Low Block Op) as (b & Here & Src).
  apply nth_error_In,filter_In in Src as [Copy _].
  assert (Copied : Gimso.copies_global md n) by
    (exists f,b,d; exact (conj (nth_error_In _ _ At) (conj (nth_error_In _ _ Here) Copy))).
  pose proof (SelectGetterSymbols.decision _ _ _ _ _ _ _ Low (nth_error_In _ _ Block) (nth_error_In _ _ Op)) as Target.
  destruct (SelectGetterLink.imported Table _ Copied Target) as (Direct & Alias & Data & _).
  destruct (SelectGetterSymbols.lookup _ n Valid) as [Present Fn].
  cbn [SelectGetterItems.global SelectGetterSymbols.remaining SelectGetterForm.get_kind] in Target,Link.
  rewrite Present,Fn,Direct,Data,Alias in Link.
  unfold SelectGetterForm.imported_ok. rewrite Target,Direct,Alias,Data,Built.
  unfold name_eqb. rewrite term_eqb_refl. exact Link.
Qed.

Local Lemma entry x : In x (items md) ->
  family_with true true md x = true ->
  (match action x with
   | Entry => if variadic_func (fn x) then Joint.adapter_ok raw V providers i os x else
       SelectRuntime.local_target (fn x) (context x) &&
       (no_local_objects (fn x) || SelectLocalInit.locals_ok (fn x) (lowered x) (context x))
   | _ => true end = true <-> adapter x).
Proof.
  intros Member Family. unfold adapter.
  assert (Variadic : action x = Entry -> variadic_func (fn x) = true ->
      Joint.adapter_ok raw V providers i os x = no_local_objects (fn x)).
  { intros Act Var. unfold Joint.adapter_ok. cbn [NextChoice.image program code]. fold md listing.
    rewrite Same. exact (AdapterListing.selected _ _ _ _ _ Valid Built Unique Member Act Var Family). }
  apply item_origin in Member as (j & f & pl & rc & At & _ & L & C & Here).
  apply SelectObligations.actions in Here as (a & -> & _). cbn [action fn lowered context].
  destruct a; try solve [split; [intros _ Bad; discriminate|reflexivity]].
  destruct (variadic_func f) eqn:Var.
  { rewrite (Variadic eq_refl Var). cbn [fn]. intuition. }
  pose proof (checked_entry md true true j f pl rc Entry Family (or_introl eq_refl) Var) as Check.
  destruct (entry_spec _ _ _ Check) as (b & bs & im & _ & _ & Locals & _).
  rewrite (SelectLocalBudget.target _ _ _ _ _ Valid (nth_error_In _ _ At) L C),Locals.
  split; [intros _ _ Bad; discriminate|reflexivity].
Qed.

Lemma item x : In x (items md) ->
  (selected md x = true <-> family_with true true md x = true /\ adapter x /\ (needs_route x = true -> route x)).
Proof.
  intro Member. unfold selected,Joint.selected_by. fold choose.
  rewrite !andb_true_iff,(common _ _ Member).
  destruct (family_with true true md x) eqn:Family; [|intuition discriminate].
  rewrite (entry _ Member Family).
  destruct (needs_route x) eqn:Need.
  - unfold route. pose proof (outside_resume x) as Resume.
    destruct (choose x); try solve [rewrite (Resume ltac:(discriminate) ltac:(discriminate)); intuition];
      try solve [intuition discriminate].
    destruct (routed _ Need Family) as (Silent & Plain & Return & Call & Get).
    rewrite Silent,Plain,Return,Call,!andb_false_l,!orb_false_r,orb_true_iff,(getter _ Member),Get.
    destruct (SelectGetterRun.external_name x); intuition discriminate.
  - destruct (no_request md x Need) as [R Thunk]. unfold choose,Joint.choose_route.
    cbn [NextChoice.image program]. fold md. unfold Joint.outside,fam_free,thunk_family,thunk_for.
    rewrite !Thunk,andb_false_r,R.
    cbn [NextChoice.image code]. fold listing. rewrite !orb_true_iff,!andb_true_iff.
    assert (Compiled : Gimso.compiles_to_amd64 md listing).
    { exists os. rewrite Same. now repeat split. }
    pose proof (binding _ _ _ true Valid Compiled Member) as Local.
    pose proof (ServiceImageJoin.local_return x) as Return.
    rewrite (getter _ Member).
    destruct (fam_silent x) eqn:Silent,(Dispatch.handles md x) eqn:Plain; try solve [intuition discriminate].
    destruct (independent _ _ Need Family Silent Plain) as [Ret|[Call|[Get Here]]]; try rewrite Here; intuition discriminate.
Qed.

(** The driver omits a function from the item list if it could not
    lower it. Keeping the file check on the left of the conjunction
    ensures that such an omission still rejects the entire file. *)
Theorem selection :
  (all_in_family selected md = true <-> all_in_family (family_with true true) md = true /\
    variadic_locals md /\ forall x, In x (items md) -> needs_route x = true -> route x).
Proof.
  assert (Body : all_in_family selected md = true -> all_in_family (family_with true true) md = true).
  { intro All. unfold all_in_family in *. rewrite forallb_forall in *. intros part Hit. specialize (All part Hit).
    destruct part as [xs|]; [|discriminate]. rewrite forallb_forall in *. intros x X.
    refine (proj1 (proj1 (item x _) (All x X))).
    unfold items. apply in_flat_map. now exists (Some xs). }
  split.
  - intro All. split; [exact (Body All)|]. rewrite <- (adapters (Body All)).
    split; intros x X; destruct (proj1 (item x X) (checked _ _ _ All X)) as (_ & EntryOK & Routes); assumption.
  - intros (All & Locals & Routes). pose proof (proj2 (adapters All) Locals) as Empty.
    unfold all_in_family in *. rewrite forallb_forall in *.
    intros part Hit. specialize (All part Hit). destruct part as [xs|]; [|discriminate].
    rewrite forallb_forall in *. intros x X.
    assert (M : In x (items md)) by (unfold items; apply in_flat_map; now exists (Some xs)).
    exact (proj2 (item x M) (conj (All x X) (conj (Empty x M) (Routes x M)))).
Qed.
End Compiled.

(** Each local variadic call needs its adapter. The linker also
    decides which files may keep local objects across calls. *)
Definition bindings :=
  (protected_leaf i = true -> Joint.has raw V providers i = false) /\
  Joint.packet_values (at_file V i) md = true /\
  (forall x, In x (items md) -> fam_variadic md x = true -> local i os x = true) /\
  forall x, In x (items md) -> needs_route x = true -> route x.

(** The linker sees the ordinary compiler's output. Its symbol table
    settles the global names, and successful encoding settles label
    uniqueness. Since we check every function, every local destination
    belongs to the set of functions we checked. *)
Theorem file_selection {T H k ge rt pad obj} :
  Gimso.validated md -> GetterSource.result SelectGetterLink.string_name md ->
  Amd64Compiled.force_pieces (Regs.module_code_allocated md) = Some os ->
  listing = Amd64AuditCompiler.output_lines os -> Encode.encode_lines pad listing = inl obj ->
  ImageEnvironment.candidate T H k md = Some (ge,rt) ->
  (Joint.file_check_with raw units V providers locate relocate library provide protected_leaf dyn local i = true <->
    SelectValidated.bodies true true md /\ variadic_locals md /\ bindings).
Proof.
  intros Valid Names Built Same Enc Table.
  pose proof (Amd64EncodeLabels.encode_lines_unique _ _ _ Enc) as Unique.
  assert (Compiled : Gimso.compiles_to_amd64 md listing) by (exists os; now repeat split).
  rewrite Same in Unique.
  assert (Bodies : all_in_family (family_with true true) md = true <-> SelectValidated.bodies true true md).
  { rewrite (SelectValidated.encoded true true md _ _ _ Valid Compiled Enc).
    exact (SelectGetterLink.named_bodies true true Names Table Valid Built). }
  assert (Closed : SelectValidated.bodies true true md -> SelectScope.closed_calls md (fun _ => true) = true).
  { intro B. apply Bodies in B.
    destruct (proj2 (SelectScope.whole (family_with true true) md)
      (conj (SelectPlain.compiled _ _ Valid Compiled) (conj (SelectRetains.retained _ _ _ B) B)))
      as (_ & _ & C & _). exact C. }
  unfold Joint.file_check_with. cbn [NextChoice.image program code]. fold md listing.
  rewrite Built,!andb_true_iff,orb_true_iff,andb_true_iff. fold selected.
  rewrite (selection Valid Built Same Unique Table),Bodies,(inventory _ _ _ Valid Compiled).
  unfold bindings. rewrite negb_true_iff,andb_false_iff.
  assert (Flat : DirectFrame.flat md (fun _ => true) = true ->
      forall x, In x (items md) -> fam_variadic md x = true -> local i os x = true).
  { intros F x X Call. rewrite (variadic_call _ _ X Call) in F. discriminate. }
  destruct (protected_leaf i),(DirectFrame.flat md (fun _ => true)); intuition discriminate.
Qed.
End Unit.
End Image.
