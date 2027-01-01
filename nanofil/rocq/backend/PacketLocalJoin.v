(** The owner of a compiled function pointer determines the local file.
    The signature test then selects either its fast or its generic entry. *)
From Backend Require ColdRequest PointerMode.
From Stdlib Require Import String List ZArith Lia Relations Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Semantics.
From Backend Require Import SelectTerms Regs Amd64File Amd64AuditCompiler SelectDriver SelectRuntime
  SelectCrossEdge FunctionImage ImageViews SelectLayout SelectWindows.
From Backend Require DirectManifest NextChoice JointFamilies LibraryOffer Sites PacketPointer
  PointerLocal PacketLocalCases PacketLocalHit PacketLocalMiss SendCut PushPlan RemoteSite CallerTag
  Amd64Compiled ImageEnvironment ImageWords SelectImportLane.
Import ListNotations.
Local Open Scope Z_scope.
Section Run.
Context {extra : list Values.ptr}.
Context {count:nat} {arms:JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Context (raw:id -> file) (locate:Z -> option (id * nat)) (units:id -> nat) (relocate:id -> string -> option Z)
  (V : @views count) (providers:list (name * id)) (library:id -> LibraryOffer.manifest) (provide:id -> name -> bool)
  (marks:id -> bool) (root:id) (first:function_call).
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Hypothesis Old : JointFamilies.BeforeRows (extra:=extra) arms raw locate units relocate V providers library provide marks root first.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Variable i : id.
Variable D : footprint.
Let w := active_world V i D.
Let ptr := JointFamilies.ptr arms.
Definition mixed T os x := exists read outside,
  RemoteSite.check_by raw V providers locate marks T i (CallerTag.mixed raw locate V providers marks read i) outside os x = true.

(** The local owner keeps the original destination test. We resolve its
    entries once and give the same words to both signature branches. *)
Lemma local_row {loader : option ColdRequest.snapshot} (Gates:SendCut.named_with (loader:=loader) (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first)
    evidence (checked loaded:ImageEnvironment.table -> list (list (list Asm.line)) -> plan_item -> Prop) grant
    (Project:forall T os x, Amd64Compiled.force_pieces (module_code_allocated (program (files i))) = Some os ->
      In x (items (program (files i))) -> ptr i os x = true -> checked T os x -> loaded T os x ->
      PointerLocal.loaded raw V providers T i x /\ exists row outside,
        RemoteSite.check_by raw V providers locate marks T i row outside os x = true /\
        forall d args sig n, DirectManifest.owner providers n = Some i -> row d args sig n = true ->
          Sites.row raw V providers locate marks i d args sig n = true) :
  PacketPointer.instruction_with (loader:=loader) (extra:=extra) (arms:=arms) raw locate units relocate V providers root first Linked Services i D
    evidence checked grant loaded PacketPointer.same.
Proof.
  intros c how os a route x ord eb off op idx d p sig args size cells need results st locals cs pt m fuel inner parent u T addr lw cap K ro arrays next before pc
    Listing Policy Called Test Built Unique X Listed Act At Dec On Checked External Reg Low Load Family Indexed Control State Machine Stop Ready Bounds Pair Value
    LocalPath Memory Guard Heap Root (n & Eq & Addr & InNames & Pin & Global & Good & Own & g & Find) Trap Flight.
  subst cap addr. pose proof Gates as (All & _ & _ & _ & View & _).
  destruct (Project T os x Built X On Checked Load) as (Loaded & row & outside & Site & Same).
  destruct (RemoteSite.decoded_by raw V providers locate marks T i row outside os x ord eb off op idx d p sig args size cells need results _
    Site Act Dec eq_refl) as (_ & _ & _ & _ & Rows).
  apply forallb_forall with (x:=n) in Rows; [|exact InNames].
  assert (Lower : ImageEnvironment.lower T n = Some lw) by (rewrite <- Low; exact Pin).
  destruct (PointerLocal.resolve_by raw locate V providers marks T i x _ args sig n lw g D (All i)
    Loaded (Same _ _ _ _ Own Rows) Lower Own Find) as (Dir & Facts & Words).
  pose proof (proj2 Loaded ord eb off op idx d p sig args size cells need results n lw g Act Dec Lower Own Find) as Private.
  assert (Laws : local_objects (fn x) <> [] -> 2^47 <= fst (local_space w) /\ stable w).
  { intro Has. pose proof (nth_error_In _ _ (proj1 (item_facts _ _ X))) as Member.
    destruct (View i) as [High Stable]. split; [exact (High (ex_intro _ _ (conj Member Has)))|exact (Stable (ex_intro _ _ (conj Member Has)))]. }
  assert (Both : forall hit, PacketLocalCases.residual (loader:=loader) (extra:=extra) (arms:=arms) raw locate units relocate V providers root first Linked Services i D how evidence hit).
  { intros [|].
    - exact (PacketLocalHit.run raw locate units relocate V providers library provide marks root first Gates Linked Services i D how evidence).
    - exact (PacketLocalMiss.run raw locate units relocate V providers library provide marks root first Gates Linked Services i D how evidence). }
  exact (Both _ os a route c inner x ord eb off op idx d p sig args size cells need results st locals cs pt m fuel parent u
    Listing Policy Called Laws Built Unique X Listed Act At Dec On Indexed Ready Control State Machine n lw g Pair Value Pin Global Own Find Dir Facts Family Words Private eq_refl).
Qed.

Theorem instruction_by {loader : option ColdRequest.snapshot} (Gates:SendCut.named_with (loader:=loader) (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first)
    evidence grant :
  PacketPointer.instruction_with (loader:=loader) (extra:=extra) (arms:=arms) raw locate units relocate V providers root first Linked Services i D
    evidence mixed grant (fun T _ x => PointerLocal.loaded raw V providers T i x) PacketPointer.same.
Proof.
  refine (local_row Gates evidence _ _ grant _).
  intros T os x _ _ _ (read & outside & Site) Load. split; [exact Load|].
  do 2 eexists. split; [exact Site|]. intros d args sig n Own. unfold CallerTag.mixed. rewrite Own.
  destruct (fast_object _ _); [tauto|]. destruct (Fin.eq_dec i i); [tauto|contradiction].
Qed.

Theorem instruction : PacketPointer.instruction (extra:=extra) (arms:=arms) raw locate units relocate V providers marks root first Linked Services i D PacketPointer.same.
Proof.
  unfold PacketPointer.instruction. refine (local_row (loader:=None) (SendCut.named_before raw V providers _ _ _ _ _ _ _ _ Old) _ _ _ _ _).
  intros T os x Built Item On Site Load. split.
  - exact (PointerLocal.legacy raw locate V providers marks T ptr i os x (conj Built (conj Item (conj On Site))) Load).
  - rewrite RemoteSite.original in Site. do 2 eexists. split; [exact Site|]. intros. assumption.
Qed.
End Run.
