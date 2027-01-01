(** A fixed function and a variadic function can both receive arguments
    in a packet. They share the proof of a call through a pointer but
    use different rules to return to their callers. *)
From Backend Require PacketPointer PacketPointerSegment SendCut PushPlan ImageWords.
From Backend Require PacketLocalJoin PointerLocal PacketCross PacketOutside PacketFixed RemoteConsumer.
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
Let E := LinkedIR.E_link_roots extra L.
Variable evidence : @SendCut.evidence count.
Local Abbreviation lines := (list (list (list line))).
Variable checked loaded : id -> ImageEnvironment.table -> lines -> plan_item -> Prop.
Variable grant : id -> PacketPointer.target_kind -> ImageEnvironment.table -> lines -> plan_item -> Z -> Values.cap -> Prop.
Hypothesis Built : forall i, built (files i).
Hypothesis Supply : forall i D, PacketPointerSegment.current (arms:=arms) raw locate V providers marks i D
  (checked i) (loaded i) (grant i).
Hypothesis Step : forall i D kind, PacketPointer.instruction_by (extra:=extra) (arms:=arms) raw locate units relocate V providers root first
  Linked Services i D evidence (checked i) (grant i kind) (loaded i) kind.

(** Both entry conventions use the same call proof. Only the return
    changes when the caller entered through an adapter. *)
Let segment i D := PacketPointerSegment.segment_by raw locate units relocate V providers marks root first Linked Services i D
  evidence (checked i) (loaded i) (grant i) (Built i) (Supply i D) (Step i D).
Lemma buffered_by : Rows.buffered_by (extra:=extra) ptr raw locate units relocate V providers root first Linked Services evidence ptr.
Proof.
  intros i D c how os A Entry Fixed Ready Build a m Listing Policy x l pc u inner Site Cut Reach Start Current Path Ledger Hit.
  assert (Test : BufferedOrigin.buffered c = true).
  { unfold BufferedOrigin.fixed_buffer in Fixed. apply andb_true_iff in Fixed as [B _]. unfold BufferedOrigin.buffered. now rewrite B,orb_true_r. }
  pose proof (segment i D c how os Entry Test Build a m Listing Policy x l pc u inner Site Cut Reach Start
    (conj Current (conj Path Ledger)) Hit) as Run.
  apply as_tree in Run. apply as_tree.
  refine (SelectRun.carry_path a E E _ _ _ _ _ _ c _ _ _ l false l pc u (fun _ _ _ _ _ h => h) _ _ Run (rt_refl _ _ _)).
  - intros last j v _ Done. exact Done.
  - intros last why v o _ Done. unfold SharedExit.at_label. rewrite Fixed.
    unfold BufferedBase.checked,BufferedBase.result in Done. rewrite Fixed in Done. destruct why; try exact Done. now left.
Qed.
Lemma adapter_by : Rows.adapter_by (extra:=extra) ptr raw locate units relocate V providers root first Linked Services evidence ptr.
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
Theorem both_by :
  Rows.adapter_by (extra:=extra) ptr raw locate units relocate V providers root first Linked Services evidence ptr /\
  Rows.buffered_by (extra:=extra) ptr raw locate units relocate V providers root first Linked Services evidence ptr.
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
Definition grant i kind T os x sig cap := match kind with
  | PacketPointer.outside => PacketOutside.grant (extra:=extra) (arms:=arms) raw locate V providers i shared T os x sig cap
  | _ => True end.
Let portable := RemoteConsumer.portable (extra:=extra) raw V providers.
Theorem packets
    (Gates : SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first)
    (Checks : PacketFixed.checks (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks root first)
    (Runtime : forall i os x, ptr i os x = true -> Indirect.child_runtime raw V providers)
    (Supply : forall i D, PacketPointerSegment.current (arms:=arms) raw locate V providers marks i D
      (PacketLocalJoin.mixed raw locate V providers marks i) (fun T _ x => PointerLocal.loaded raw V providers T i x) (grant i))
    linked services :
  Rows.adapter_by (extra:=extra) ptr raw locate units relocate V providers root first linked services portable ptr /\
  Rows.buffered_by (extra:=extra) ptr raw locate units relocate V providers root first linked services portable ptr.
Proof.
  refine (both_by raw locate units relocate V providers marks root first linked services portable
    (PacketLocalJoin.mixed raw locate V providers marks) (fun i T _ x => PointerLocal.loaded raw V providers T i x)
    grant (proj1 Gates) Supply _).
  intros i D kind. destruct kind.
  - exact (PacketLocalJoin.instruction_by raw locate units relocate V providers library provide marks root first linked services i D Gates portable _).
  - exact (PacketCross.instruction_by raw locate units relocate V providers library provide marks root first linked services i D Gates Checks
      (Runtime i) portable (fun _ _ _ _ _ _ Exit => Exit (fun _ => eq_refl)) _ _ _).
  - exact (PacketOutside.outside_by raw locate units relocate V providers library provide marks root first Gates linked services i D shared
      portable _ (grant i PacketPointer.outside) _ (fun _ _ _ _ _ Given => Given)).
Qed.

(** The image proof can use the two calling conventions as soon as it
    has a rule for each kind of successful call. *)
Theorem both
  (Run : gates -> forall linked services i D kind, PacketPointer.instruction (extra:=extra) (arms:=arms) raw locate units relocate V providers marks root first linked services i D kind) :
  gates -> forall linked services,
  Rows.adapter (extra:=extra) ptr raw locate units relocate V providers root first linked services ptr /\
  Rows.buffered (extra:=extra) ptr raw locate units relocate V providers root first linked services ptr.
Proof.
  intros G linked services.
  exact (both_by raw locate units relocate V providers marks root first linked services
    (PushPlan.actual (extra:=extra) raw V providers)
    (fun i T os x => Sites.full raw V providers locate marks T i os x = true)
    (fun _ T _ _ => ImageWords.targets raw locate V providers marks T ptr)
    (fun i _ T _ x _ _ => Indirect.outside (extra:=extra) raw locate V providers T (JointFamilies.abort arms) i x)
    (proj1 G) (PacketPointerSegment.legacy raw locate units relocate V providers library provide marks root first G)
    (Run G linked services)).
Qed.
End Consumer.
