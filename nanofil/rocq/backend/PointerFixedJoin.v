(** A fixed caller can reach a function in its own file through either entry.
    The tag comparison chooses which local proof resumes the caller. *)
From Stdlib Require Import String List ZArith Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values.
From Backend Require PointerRuntime PointerEdge PointerFrames PointerMode ColdRequest Gimso.
From Backend Require Import SelectTerms Regs Located SelectDriver SelectRouting FunctionImage ImageViews
  SelectCrossEdge SelectRuntime SelectWindows.
From Backend Require Rows CallerCursor LocalHit LocalMiss LocalBridgeCases ReturnCut JointFamilies
  NextChoice DirectManifest LibraryOffer Amd64Compiled CallerBranches SendCut PacketFixed PacketPointerSegment
  PacketLocalJoin PacketPointerRows PointerLocal CallerTag RemoteConsumer PushPlan Indirect OutsideRow.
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
Let L := NextChoice.links files (DirectManifest.owner providers).
Hypothesis Old : JointFamilies.BeforeRows (extra:=extra) arms raw locate units relocate V providers library provide marks root first.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let ptr := JointFamilies.ptr arms.
Lemma fixed_with {loader:option ColdRequest.snapshot} shared evidence
    (Reports : PointerEdge.reports (loader:=loader) (extra:=extra) raw locate relocate V providers evidence)
    (Replies : PointerFrames.replies (arms:=arms) (loader:=loader) (extra:=extra) raw locate units relocate V providers root first shared)
    (Gates : SendCut.named_with (loader:=loader) (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first)
    (Checks : PacketFixed.checks_with (snapshot:=loader) (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks root first)
    (Ordinary : SendCut.ordinary_by raw V providers (Rows.effect loader extra L) evidence)
    (Runtime : forall i os x, ptr i os x = true -> PointerRuntime.reached_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first)
    (Supply : forall i D, CallerBranches.current (loader:=loader) (extra:=extra) (arms:=arms) raw locate V providers marks i D shared) :
  Rows.fixed_with (loader:=loader) (extra:=extra) ptr raw locate units relocate V providers root first Linked Services (PointerMode.policy (loader:=loader) (extra:=extra) raw V providers ptr locate units relocate root first evidence) ptr.
Proof.
  intros i D c os A md ge w Called Ready Built a route Listing Policy x l pc u Site Cut Machine Tracked On.
  destruct (CallerCursor.item raw locate units relocate V providers library provide marks root first Gates Checks evidence Reports Ordinary Linked Services i D shared Replies (Supply i D) (Runtime i)
    c os a route x l pc u Listing Policy Called Built Site Cut Machine Tracked On)
    as [(ord & eb & off & op & idx & d & p & sig & args & size & cells & need & results & parent & n & lw & g &
      -> & Act & At & Dec & Control & State & Pair & Value & Pin & Global & Own & Found & Find & Facts & Family & Words & Private)|Run].
  2: { eapply settle_by; [|exact Run]. intros last j v _ [Y Out]. exists last. split; [apply rt_refl|].
       split; [exact Y|]. destruct Out as [Normal|[Guard Pending]]; [now left|right; split; [exact Guard|now left]]. }
  destruct Site as (X & Fn & Listed & _).
  destruct l as [[f st locals doom pt] cs m fuel]. pose proof Control as (Doom & _).
  cbn [lc_frame lf_fn lf_doomed] in Fn,Doom. subst f doom.
  pose proof Gates as (All & _ & _ & _ & View & _).
  destruct (All i) as (_ & _ & (out & Build & Lines & Unique) & _).
  change (Amd64Compiled.force_pieces (module_code_allocated md) = Some out) in Build. rewrite Built in Build. injection Build as <-.
  rewrite Lines in Unique.
  assert (Laws : local_objects (fn x) <> [] -> 2^47 <= fst (local_space w) /\ stable w).
  { intro Has. pose proof (nth_error_In _ _ (proj1 (item_facts _ _ X))) as Member.
    destruct (View i) as [High Stable]. split; [exact (High (ex_intro _ _ (conj Member Has)))|exact (Stable (ex_intro _ _ (conj Member Has)))]. }
  assert (Both : forall hit, LocalBridgeCases.residual (loader:=loader) (extra:=extra) (arms:=arms) raw locate units relocate V providers root first evidence Linked Services i D hit).
  { intros [|].
    - exact (LocalHit.run raw locate units relocate V providers library provide marks root first Gates evidence Linked Services i D).
    - exact (LocalMiss.run raw locate units relocate V providers library provide marks root first Gates evidence Linked Services i D). }
  exact (Both _ _ (ReturnCut.local_by (Gimso.ir_runs (Rows.effect loader extra L)) w ge) os a route c x ord eb off op idx d p sig args size cells need results st locals cs pt m fuel parent u
    Listing Policy Called Laws Built Unique X Listed Act At Dec On Tracked Control State Machine n lw g Pair Value Pin Global Own Found Find Facts Family Words Private eq_refl).
Qed.

(** A direct caller can use the same inventory as a packet caller.
    Only a call into another file can select the new variadic row. *)
Lemma inventory {loader:option ColdRequest.snapshot} shared
    (Current : forall i D, PacketPointerSegment.current (arms:=arms) raw locate V providers marks i D
      (PacketLocalJoin.mixed raw locate V providers marks i) (fun T _ x => PointerLocal.loaded raw V providers T i x)
      (PacketPointerRows.grant_with (loader:=loader) (extra:=extra) (arms:=arms) raw locate V providers shared i)) :
  forall i D, CallerBranches.current (loader:=loader) (extra:=extra) (arms:=arms) raw locate V providers marks i D shared.
Proof.
  intros i D os x Build Item On.
  destruct (Current i D os x Build Item On) as (T & row & outside & Reg & Low & Site & Clear & (read & test & Check) & Load & Give).
  exists T,row,outside. refine (conj Reg (conj Low (conj Site (conj Clear (conj _ (conj Load Give)))))).
  do 2 eexists. split; [exact Check|]. intros d args sig n Own. unfold CallerTag.mixed. rewrite Own.
  destruct (fast_object _ _); [tauto|]. destruct (Fin.eq_dec i i); [tauto|contradiction].
Qed.
Theorem portable shared
    (Named : SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first)
    (Checks : PacketFixed.checks (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks root first)
    (Runtime : forall i os x, ptr i os x = true -> PointerRuntime.reached (extra:=extra) raw locate units relocate V providers root first)
    (Current : forall i D, PacketPointerSegment.current (arms:=arms) raw locate V providers marks i D
      (PacketLocalJoin.mixed raw locate V providers marks i) (fun T _ x => PointerLocal.loaded raw V providers T i x)
      (PacketPointerRows.grant (extra:=extra) (arms:=arms) raw locate V providers shared i)) :
  Rows.fixed_by (extra:=extra) ptr raw locate units relocate V providers root first Linked Services
    (RemoteConsumer.portable (extra:=extra) raw V providers) ptr.
Proof.
  exact (fixed_with (loader:=None) shared (RemoteConsumer.portable (extra:=extra) raw V providers) I I Named Checks
    (SendCut.ordinary_return raw V providers (RemoteConsumer.portable (extra:=extra) raw V providers) (fun _ _ _ _ _ _ Exit => Exit (fun _ => eq_refl))) Runtime (inventory shared Current)).
Qed.

Theorem fixed : Rows.fixed (extra:=extra) ptr raw locate units relocate V providers root first Linked Services ptr.
Proof.
  refine (fixed_with (loader:=None) (fun _ => None) (PushPlan.actual (extra:=extra) raw V providers) I I
    (SendCut.named_before raw V providers _ _ _ _ _ _ _ _ Old) (or_introl Old) (SendCut.ordinary_return raw V providers (PushPlan.actual (extra:=extra) raw V providers) (fun _ _ _ _ _ _ H => H)) _ _).
  - intros i os x On. pose proof Old as (_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Need) & _).
    destruct (Need (ex_intro _ i (ex_intro _ os (ex_intro _ x On)))) as (_ & Runtime & _). now apply PointerRuntime.legacy.
  - intros i D os x Build Item On.
    destruct (PacketPointerSegment.legacy raw locate units relocate V providers library provide marks root first Old i D os x Build Item On)
      as (T & row & outside & Reg & Low & Site & Clear & Check & Load & Give).
    exists T,row,outside. refine (conj Reg (conj Low (conj Site (conj Clear (conj _ (conj _ _)))))).
    + do 2 eexists. split; [exact Check|]. intros. assumption.
    + exact (PointerLocal.legacy raw locate V providers marks T ptr i os x (conj Build (conj Item (conj On Check))) Load).
    + intros kind addr lw cap ord eb pos op idx out p sig args size cells need results Act Dec Target.
      destruct kind; [exact I|exact I|].
      pose proof (Give _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Act Dec Target) as Service.
      intros n base ord0 eb0 off0 op0 idx0 d0 p0 args0 size0 cells0 need0 results0 Eq Out Own Act0 Dec0.
      unfold Indirect.outside in Service. rewrite Act0,Dec0 in Service.
      destruct (Service n base Out) as (g & arm & generic & key & Decl & Route & Rows).
      destruct arm. unfold OutsideRow.route in Route. destruct (Z.eqb _ _); [discriminate|].
      exists g,generic,key. now split.
Qed.
End Run.
