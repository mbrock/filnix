(** A fixed function and a variadic function can both receive arguments
    in a packet. They share the proof of a call through a pointer but
    use different rules to return to their callers. *)
From Backend Require PointerRuntime PointerMode PointerEdge PointerFrames ColdRequest.
From Backend Require PacketPointer PacketPointerSegment SendCut PushPlan ImageWords.
From Backend Require PacketLocalJoin PointerLocal PacketCross PacketOutside PacketFixed RemoteConsumer.
From Backend Require OutsideCheck OutsideChoice OutsideDispatch OutsideEvidence OutsideRow OutsideService CallerTag
  RemoteFixedSite RemoteVariadic PointerPlan FixedActivation OpenIR.
From Nanofil Require Import ExternalMachine.
From Stdlib Require Import String List ZArith Bool Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Steps.
From Backend Require Import Asm Amd64Flow SelectTerms Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64ProcedureLoop
  Amd64File Amd64AuditCompiler Amd64StaticUsesLines Located LocatedAllocation SelectRep SelectStack
  SelectCall SelectRuntime SelectInv SelectRetained SelectInvoke SelectMoves SelectFragment
  SelectAdapterFrame SelectImport SelectImportLane SelectRouting SelectCrossEdge FunctionImage ImageViews
  Text SelectAuxSlot SelectTrack SelectLayout SelectCopy SelectLiveness SelectFamilies LocatedTyped
  EmitInst SelectDirect Amd64AuditInterface Amd64AuditWorld Amd64Survives SelectEntry SelectInstall
  SelectHomes SelectWire SelectReservation SelectWindows SelectDriver.
From Backend Require SelectSuspended SelectMixed BufferedOrigin Lift ExitHistory DirectManifest
  NextChoice JointFamilies JointInvariant LibraryOffer SelectDynamicForm SelectGenericSetup
  SelectFastWindow SelectFastForm SelectReservation.
From Backend Require AdapterCases AdapterExit BufferedBase BufferedInvoke BufferedCut BufferedLet BufferedPush
  FixedSender BufferEntry Ledger SharedExit PacketRoot RootCut Rows PacketPointerBridge PointerClass Sites
  Inventory ImageEnvironment Indirect SelectRejected SelectRun OpenLocated.
From Backend Require Import Amd64Compiled Amd64Labels SelectReturn SelectFile SelectDriver.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Run.
Context {loader : option ColdRequest.snapshot}.
Context {extra : list Values.ptr}.
Context {count:nat} {arms:JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Context (raw:id -> file) (locate:Z -> option (id * nat)) (units:id -> nat) (relocate:id -> string -> option Z)
  (V : @views count) (providers:list (name * id)) (library:id -> LibraryOffer.manifest) (provide:id -> name -> bool)
  (marks:id -> bool) (root:id) (first:function_call).
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let ptr := JointFamilies.ptr arms.
Let E := Rows.effect loader extra L.
Variable evidence : @SendCut.evidence count.
Let policy := PointerMode.policy (loader:=loader) (extra:=extra) raw V providers ptr locate units relocate root first evidence.
Local Abbreviation lines := (list (list (list line))).
Variable checked loaded : id -> ImageEnvironment.table -> lines -> plan_item -> Prop.
Variable grant : id -> PacketPointer.target_kind -> ImageEnvironment.table -> lines -> plan_item -> Z -> Values.cap -> Prop.
Hypothesis Built : forall i, built (files i).
Hypothesis Supply : forall i D, PacketPointerSegment.current (arms:=arms) raw locate V providers marks i D
  (checked i) (loaded i) (grant i).
Hypothesis Step : forall i D kind, PacketPointer.instruction_with (loader:=loader) (extra:=extra) (arms:=arms) raw locate units relocate V providers root first
  Linked Services i D evidence (checked i) (grant i kind) (loaded i) kind.

(** Both entry conventions use the same call proof. Only the return
    changes when the caller entered through an adapter. *)
Let segment i D := PacketPointerSegment.segment_with (loader:=loader) raw locate units relocate V providers marks root first Linked Services i D
  evidence (checked i) (loaded i) (grant i) (Built i) (Supply i D) (Step i D).
Lemma buffered_by : Rows.buffered_with (loader:=loader) (extra:=extra) ptr raw locate units relocate V providers root first Linked Services policy ptr.
Proof.
  intros i D c how os A Entry Fixed Ready Build a m Listing Policy x l pc u inner Site Cut Reach Start Current Path Ledger Hit.
  assert (Test : BufferedOrigin.buffered c = true).
  { unfold BufferedOrigin.fixed_buffer in Fixed. apply andb_true_iff in Fixed as [B _]. unfold BufferedOrigin.buffered. now rewrite B,orb_true_r. }
  pose proof (segment i D c how os Entry Test Build a m Listing Policy x l pc u inner Site Cut Reach Start
    (conj Current (conj Path Ledger)) Hit) as Run.
  apply as_tree in Run. apply as_tree.
  refine (SelectRun.carry_path a E E _ _ _ _ _ _ c _ _ _ l false l pc u (fun _ _ _ _ _ h => h) _ _ Run (rt_refl _ _ _)).
  - intros last j v _ Done. exact Done.
  - intros last why v o _ Done. destruct loader.
    + unfold BufferedBase.checked,BufferedBase.result in Done. unfold BufferedBase.result. rewrite Fixed in Done |- *. destruct why; try exact Done. now left.
    + unfold SharedExit.at_label. rewrite Fixed.
    unfold BufferedBase.checked,BufferedBase.result in Done. rewrite Fixed in Done. destruct why; try exact Done. now left.
Qed.
Lemma adapter_by : Rows.adapter_with (loader:=loader) (extra:=extra) ptr raw locate units relocate V providers root first Linked Services policy ptr.
Proof.
  intros i D c Test os A md ge w Entry Build a m Listing Policy x l pc u inner Site Cut Reach Start Current Path Ledger Hit.
  assert (Buffer : BufferedOrigin.buffered c = true) by (unfold BufferedOrigin.buffered; now rewrite Test).
  pose proof (RootCut.ready _ _ _ _ _ _ _ _ _ _ _ _ _ Current) as Initial.
  pose proof (PacketPointerBridge.bridge w md os a ge m c Test Initial) as Bridge.
  pose proof (segment i D c BufferedOrigin.ordinary os Entry Buffer Build a m Listing Policy x l pc u inner Site Cut Reach Start
    (conj (proj1 (Bridge [] _ _ _ _) Current) (conj Path Ledger)) Hit) as Run.
  apply AdapterExit.provider. apply as_tree in Run. apply as_tree.
  refine (SelectRun.carry_path a E E _ _ _ _ _ _ c _ _ _ l false l pc u (fun _ _ _ _ _ h => h) _ _ Run (rt_refl _ _ _)).
  - intros last j v _ [[Eq [At Cases]]|[On [Eq Shim]]].
    2: { right. split; [exact On|]. split; [exact Eq|].
         destruct Shim as (idx & f & pl & rc & Site0 & Stack & Fixed & Private & Size & Types & Slots & Site1 & b & Next & Rest).
         exists idx,f,pl,rc. do 8 (split; [assumption|]). exists b. split; [now apply Bridge|exact Rest]. }
    left. split; [exact Eq|]. split; [exact At|].
    destruct Cases as [(b & Next & Rest)|(dest & b & Next & Rest)].
    + left. exists b. split; [now apply Bridge|exact Rest].
    + right. exists dest,b. split; [now apply Bridge|exact Rest].
  - intros last why v o _ Done. unfold BufferedBase.checked,BufferedBase.result,BufferedOrigin.fixed_buffer in Done.
    rewrite Test,andb_false_r in Done. exact Done.
Qed.
Theorem both_with :
  Rows.adapter_with (loader:=loader) (extra:=extra) ptr raw locate units relocate V providers root first Linked Services policy ptr /\
  Rows.buffered_with (loader:=loader) (extra:=extra) ptr raw locate units relocate V providers root first Linked Services policy ptr.
Proof. exact (conj adapter_by buffered_by). Qed.
End Run.
Section Consumer.
Context {extra : list Values.ptr}.
Context {count:nat} {arms:JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Context (raw:id -> file) (locate:Z -> option (id * nat)) (units:id -> nat) (relocate:id -> string -> option Z)
  (V : @views count) (providers:list (name * id)) (library:id -> LibraryOffer.manifest) (provide:id -> name -> bool)
  (marks:id -> bool) (root:id) (first:function_call).
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let ptr := JointFamilies.ptr arms.
Let gates := JointFamilies.BeforeRows (extra:=extra) arms raw locate units relocate V providers library provide marks root first.

(** A compiled target gets its entry from its owner. Only an outside
    target needs a service grant, and only at the selected instruction. *)
Variable shared : Z -> option string.
Definition grant_with {loader : option ColdRequest.snapshot} i kind T os x sig cap := match kind with
  | PacketPointer.outside => PacketOutside.grant (loader:=loader) (extra:=extra) (arms:=arms) raw locate V providers i shared T os x sig cap
  | _ => True end.
Definition grant := grant_with (loader:=None).
Let portable := RemoteConsumer.portable (extra:=extra) raw V providers.
Theorem packets_with {loader : option ColdRequest.snapshot} evidence
    (Reports : PointerEdge.reports (loader:=loader) (extra:=extra) raw locate relocate V providers evidence)
    (Ordinary : SendCut.ordinary_by raw V providers (Rows.effect loader extra (NextChoice.links files (DirectManifest.owner providers))) evidence)
    (Replies : PointerFrames.replies (arms:=arms) (loader:=loader) (extra:=extra) raw locate units relocate V providers root first shared)
    (Gates : SendCut.named_with (loader:=loader) (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first)
    (Checks : PacketFixed.checks_with (snapshot:=loader) (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks root first)
    (Runtime : forall i os x, ptr i os x = true -> PointerRuntime.reached_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first)
    (Supply : forall i D, PacketPointerSegment.current (arms:=arms) raw locate V providers marks i D
      (PacketLocalJoin.mixed raw locate V providers marks i) (fun T _ x => PointerLocal.loaded raw V providers T i x) (grant_with (loader:=loader) i))
    linked services :
  Rows.adapter_with (loader:=loader) (extra:=extra) ptr raw locate units relocate V providers root first linked services (PointerMode.policy (loader:=loader) (extra:=extra) raw V providers ptr locate units relocate root first evidence) ptr /\
  Rows.buffered_with (loader:=loader) (extra:=extra) ptr raw locate units relocate V providers root first linked services (PointerMode.policy (loader:=loader) (extra:=extra) raw V providers ptr locate units relocate root first evidence) ptr.
Proof.
  refine (both_with (loader:=loader) raw locate units relocate V providers marks root first linked services evidence
    (PacketLocalJoin.mixed raw locate V providers marks) (fun i T _ x => PointerLocal.loaded raw V providers T i x)
    (grant_with (loader:=loader)) (proj1 Gates) Supply _).
  intros i D kind. destruct kind.
  - exact (PacketLocalJoin.instruction_by raw locate units relocate V providers library provide marks root first linked services i D Gates evidence _).
  - exact (PacketCross.instruction_by raw locate units relocate V providers library provide marks root first linked services i D Gates Checks
      (Runtime i) evidence Reports Ordinary _ _ _).
  - exact (PacketOutside.outside_by raw locate units relocate V providers library provide marks root first Gates linked services i D shared
      evidence _ (grant_with (loader:=loader) i PacketPointer.outside) _ Replies (fun _ _ _ _ _ Given => Given)).
Qed.
Theorem packets
    (Gates : SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first)
    (Checks : PacketFixed.checks (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks root first)
    (Runtime : forall i os x, ptr i os x = true -> PointerRuntime.reached (extra:=extra) raw locate units relocate V providers root first)
    (Supply : forall i D, PacketPointerSegment.current (arms:=arms) raw locate V providers marks i D
      (PacketLocalJoin.mixed raw locate V providers marks i) (fun T _ x => PointerLocal.loaded raw V providers T i x) (grant i))
    linked services :
  Rows.adapter_by (extra:=extra) ptr raw locate units relocate V providers root first linked services portable ptr /\
  Rows.buffered_by (extra:=extra) ptr raw locate units relocate V providers root first linked services portable ptr.
Proof. exact (packets_with (loader:=None) portable I (SendCut.ordinary_return raw V providers portable (fun _ _ _ _ _ _ Exit => Exit (fun _ => eq_refl))) I Gates Checks Runtime Supply linked services). Qed.

(** The check identifies the entry but cannot say how a library routine
    changes memory. The runtime owes a reply at the checked PC on a
    match and the declared adapter contract on a miss. *)
Definition answers i os x T cap := forall ord eb pos op idx out p tag args size cells need results n base,
  let d := binding_of (context x) out in let w := at_file V i in
  SelectDriver.action x = Instruction ord eb pos op ->
  SelectDynamicForm.decode op = Some (idx,out,p,tag,args,size,cells,need,results) ->
  cap = Fn n -> Inventory.outside T n base -> DirectManifest.owner providers n = None ->
  if tag =? OutsideRow.object_tag w n then
    forall q g entry key D s, OutsideDispatch.checked_pc (raw i) os x = Some q ->
      site_name s = n -> site_result s = d -> site_args s = args ->
      OutsideChoice.selected (DirectManifest.owner providers) files locate i (active_world V i D) shared s tag g entry key ->
      forall how c l xs v, OutsideService.service (extra:=extra) files locate i (active_world V i D)
        shared how c l s xs g tag entry key q v
  else forall g, OutsideRow.lookup w n = Some g ->
    OutsideRow.route tag (OutsideRow.object_tag w n) = Some OutsideRow.Adapter ->
    exists generic key, forall D, OutsideRow.row (OpenIR.E_roots extra) files locate i (active_world V i D)
      (JointFamilies.abort arms) n base g generic key OutsideRow.Adapter (OutsideRow.object_tag w n) d args.

(** An image with a loader snapshot needs only the check here. The
    runtime answers later, when the caller reaches the call. *)
Definition owed {loader : option ColdRequest.snapshot} i os x T cap :=
  match loader with None => answers i os x T cap | Some _ => True end.
Lemma authorize {loader} i os x T row sig cap :
  OutsideCheck.check raw locate V providers marks T shared i row os x = true -> owed (loader:=loader) i os x T cap ->
  PacketOutside.grant (loader:=loader) (extra:=extra) (arms:=arms) raw locate V providers i shared T os x sig cap.
Proof.
  intros Check Reply n base ord eb pos op idx out p args size cells need results Eq Out Own Act Dec.
  destruct (Z.eqb_spec sig (OutsideRow.object_tag (at_file V i) n)) as [Same|Miss].
  - destruct (OutsideCheck.hit raw locate V providers marks T shared i row os x ord eb pos op idx out p sig args size cells need results
      _ n base Check Act Dec eq_refl Out Own Same) as (q & g & entry & key & PC & Select).
    exists q. split; [exact PC|]. destruct loader; [exists g,entry,key; exact Select|].
    specialize (Reply ord eb pos op idx out p sig args size cells need results n base Act Dec Eq Out Own).
    rewrite (proj2 (Z.eqb_eq _ _) Same) in Reply. unfold OutsideEvidence.row,OutsideChoice.choose,OutsideRow.route.
    rewrite Own,<- Same,Z.eqb_refl. exists g,entry,key. intros D s Name Res Args.
    pose proof (Select D s Name Res Args) as Choice.
    exact (conj Choice (Reply q g entry key D s PC Name Res Args Choice)).
  - destruct (OutsideCheck.miss raw locate V providers marks T shared i row os x ord eb pos op idx out p sig args size cells need results
      _ n base Check Act Dec eq_refl Out Own Miss) as (g & Decl & Route).
    destruct loader; [now exists g|].
    specialize (Reply ord eb pos op idx out p sig args size cells need results n base Act Dec Eq Out Own).
    rewrite (proj2 (Z.eqb_neq _ _) Miss) in Reply.
    destruct (Reply g Decl Route) as (generic & key & Rows). exists g,generic,key. now split.
Qed.

(** One mixed check supplies the remote scan and all three instruction
    cases. The check says nothing about unnamed pointers, so the caller
    must still exclude them at each enabled site. *)
Section Checked.
Context (T : ImageEnvironment.table) (read : Z -> option Z)
    (Reg : Indirect.registry raw V providers T)
    (Low : forall n, function_lower (shared_world V) n = ImageEnvironment.lower T n).
Definition supply {loader : option ColdRequest.snapshot} :=
  forall i os x, force_pieces (module_code_allocated (program (files i))) = Some os ->
  In x (items (program (files i))) -> ptr i os x = true ->
  OutsideCheck.check raw locate V providers marks T shared i (CallerTag.mixed raw locate V providers marks read i) os x = true /\
  PointerLocal.loaded raw V providers T i x /\ Indirect.clear raw V providers i x /\
  forall D addr lw cap, PacketPointer.classified raw V providers i D PacketPointer.outside T addr lw cap -> owed (loader:=loader) i os x T cap.

Lemma checked_with {loader} : supply (loader:=loader) -> forall i D, PacketPointerSegment.current (arms:=arms) raw locate V providers marks i D
    (PacketLocalJoin.mixed raw locate V providers marks i) (fun T _ x => PointerLocal.loaded raw V providers T i x) (grant_with (loader:=loader) i).
Proof.
  intros Supply i D os x Build Item On. destruct (Supply i os x Build Item On) as (Check & Load & Clear & Reply).
  pose proof Check as Site. unfold OutsideCheck.check in Site. apply andb_true_iff in Site as [_ Site].
  exists T,(CallerTag.mixed raw locate V providers marks read i),(OutsideCheck.outside raw locate V providers T shared i).
  refine (conj Reg (conj Low (conj Site (conj Clear (conj _ (conj Load _)))))).
  - exists read,(OutsideCheck.outside raw locate V providers T shared i). exact Site.
  - intros kind addr lw cap ord eb pos op idx out p sig args size cells need results Act Dec Target.
    destruct kind; [exact I|exact I|exact (authorize (loader:=loader) i os x T _ sig cap Check (Reply D addr lw cap Target))].
Qed.
Hypothesis Supply : supply (loader:=None).
Definition checked_current := checked_with (loader:=None) Supply.

Lemma checked_checks
    (Local : PointerPlan.named_only (JointFamilies.local arms))
    (Initial : FixedActivation.admission (at_file V root) (files root) first)
    (Scan : forall i, RemoteFixedSite.combined raw locate V providers read ptr i = true /\ RemoteVariadic.stable V read i) :
  PacketFixed.checks (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks root first.
Proof.
  right. exists read. split; [exact Local|]. split; [exact Initial|]. split.
  2: { intro i. split; [exists true; exact (proj1 (Scan i))|exact (proj2 (Scan i))]. }
  intros i os x Build Item On. pose proof (proj1 (Supply i os x Build Item On)) as Check.
  unfold OutsideCheck.check in Check. apply andb_true_iff in Check as [_ Site].
  exists T,(OutsideCheck.outside raw locate V providers T shared i). exact (conj Low Site).
Qed.

Theorem checked_packets
    (Gates : SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first)
    (Local : PointerPlan.named_only (JointFamilies.local arms))
    (Initial : FixedActivation.admission (at_file V root) (files root) first)
    (Scan : forall i, RemoteFixedSite.combined raw locate V providers read ptr i = true /\ RemoteVariadic.stable V read i)
    (Runtime : forall i os x, ptr i os x = true -> PointerRuntime.reached (extra:=extra) raw locate units relocate V providers root first)
    linked services :
  Rows.adapter_by (extra:=extra) ptr raw locate units relocate V providers root first linked services portable ptr /\
  Rows.buffered_by (extra:=extra) ptr raw locate units relocate V providers root first linked services portable ptr.
Proof.
  exact (packets Gates (checked_checks Local Initial Scan) Runtime checked_current linked services).
Qed.
End Checked.

(** The image proof can use the two calling conventions as soon as it
    has a rule for each kind of successful call. *)
Theorem both
  (Run : gates -> forall linked services i D kind, PacketPointer.instruction (extra:=extra) (arms:=arms) raw locate units relocate V providers marks root first linked services i D kind) :
  gates -> forall linked services,
  Rows.adapter (extra:=extra) ptr raw locate units relocate V providers root first linked services ptr /\
  Rows.buffered (extra:=extra) ptr raw locate units relocate V providers root first linked services ptr.
Proof.
  intros G linked services.
  exact (both_with (loader:=None) raw locate units relocate V providers marks root first linked services
    (PushPlan.actual (extra:=extra) raw V providers)
    (fun i T os x => Sites.full raw V providers locate marks T i os x = true)
    (fun _ T _ _ => ImageWords.targets raw locate V providers marks T ptr)
    (fun i _ T _ x _ _ => Indirect.outside (extra:=extra) raw locate V providers T (JointFamilies.abort arms) i x)
    (proj1 G) (PacketPointerSegment.legacy raw locate units relocate V providers library provide marks root first G)
    (Run G linked services)).
Qed.
End Consumer.
