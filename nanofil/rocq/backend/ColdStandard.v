(** A caller can enter through its direct label, an adapter or a
    buffered packet. The same loader snapshot supplies the table
    getters in all three cases. The runtime still has to preserve the
    words that startup read and account for successful library replies. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Amd64Machine Amd64Compiled Regs SelectTerms SelectRuntime
  SelectCrossEdge FunctionImage ImageViews SelectDriver.
From Backend Require ColdSelect ColdDynamic ColdFixedExternal ColdOrdinaryGetter ColdAdapterCases
  ColdBuffered ColdCrossing ColdRequest ColdAlternative Frozen ImageEnvironment DirectManifest
  NextChoice LibraryOffer DirectGetter MixedCalls JointFamilies Joint SendCut DirectGrants
  LinkedStack FixedActivation Indirect IndirectStartup LocalStartup LocalRule Ownership
  PortableStart PortableCrossing RemoteFixedSite PointerRuntime PointerFrames PointerLocal
  PacketFixed PacketPointer PacketPointerRows OutsideCheck JointCallProof LiveReturn.

Section Image.
Context {extra : list Values.ptr} {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable marks : id -> bool.
Variable start : id.
Variable first : function_call.
Variable T : ImageEnvironment.table.
Variable data : list Frozen.object.
Variable hs : list Frozen.handle.
Variable storage : Frozen.store.
Variable frames : list Frozen.frame.
Variable gs : list Frozen.global.
Variable abort : Indirect.decoder.
Variable shared : Z -> option string.
Variable v : machine.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let request := @IndirectStartup.calls count.
Let ptr := PortableStart.pointer raw V providers marks.
Let arms := MixedCalls.arms raw units relocate V providers ptr abort.
Let read := RemoteFixedSite.loaded raw V providers T request ptr v.
Let loader := Some (ColdRequest.Snapshot T data hs storage frames gs).
Let plain := DirectGetter.provided files locate relocate V.
Let provide := ColdAlternative.provided files locate relocate V T data hs storage frames gs.

(** Both scans check fixed destinations. The nested scan also checks
    the destination listings, which the converted caller uses separately. *)
Theorem select (nested:bool) (Linked:image_linked files locate units relocate) (Services:direct_services files locate V) :
  SendCut.named_with (extra:=extra) (loader:=loader) (arms:=arms) raw V providers locate units relocate library provide marks start first ->
  FixedActivation.admission (at_file V start) (files start) first ->
  DirectGrants.guarded_grants files V first locate relocate ->
  Joint.Supply_with (extra:=extra) (loader:=loader) raw units V providers locate relocate library plain marks start first ->
  LinkedStack.on_stack raw V providers start first -> Indirect.registry raw V providers T ->
  (forall n, function_lower (shared_world V) n = ImageEnvironment.lower T n) ->
  PortableStart.valid raw locate V providers marks T shared v = true ->
  (if nested then PortableCrossing.loader raw locate units relocate V providers library read ptr &&
     PortableStart.listings raw locate units relocate V providers library marks read
   else RemoteFixedSite.loader raw locate V providers T request ptr v) = true ->
  LocalStartup.check raw units relocate V providers v = true ->
  IndirectStartup.check raw V providers T request v = true ->
  LocalStartup.preserved raw units relocate V providers v ->
  IndirectStartup.preserved raw V providers T request v -> RemoteFixedSite.preserved raw V providers T request ptr v ->
  (forall i os x, force_pieces (module_code_allocated (program (files i))) = Some os ->
    In x (items (program (files i))) -> ptr i os x = true -> Indirect.clear raw V providers i x) ->
  (forall i os x, force_pieces (module_code_allocated (program (files i))) = Some os ->
    In x (items (program (files i))) -> ptr i os x = true -> forall D addr lw cap,
    PacketPointer.classified raw V providers i D PacketPointer.outside T addr lw cap ->
    PacketPointerRows.answers (extra:=extra) (arms:=arms) raw locate V providers shared i os x T cap) ->
  PointerFrames.replies (extra:=extra) (arms:=arms) (loader:=loader) raw locate units relocate V providers start first shared ->
  ColdFixedExternal.replies (extra:=extra) raw locate units relocate V providers library marks start first T data hs storage frames gs ->
  ColdAdapterCases.replies (extra:=extra) raw locate units relocate V providers library marks start first T data hs storage frames gs ->
  ColdBuffered.replies (extra:=extra) raw locate units relocate V providers library marks start first T data hs storage frames gs ->
  ColdCrossing.select (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs ptr Linked Services.
Proof.
  intros Named Admission Grants Supply Stack Reg Low Valid Dispatch LocalTest Objects Preserve Held More Clear Reply Frames Fixed Adapter Buffered.
  pose proof Named as (Good & _ & _ & Targets & _ & _ & _ & [Pass _] & _).
  assert (Sites : forall i os x, force_pieces (module_code_allocated (program (files i))) = Some os ->
    In x (items (program (files i))) -> ptr i os x = true ->
    PortableStart.caller raw locate V providers marks T shared v i os x = true /\ PointerLocal.loaded raw V providers T i x /\
    Indirect.clear raw V providers i x /\ forall D addr lw cap,
    PacketPointer.classified raw V providers i D PacketPointer.outside T addr lw cap ->
    PacketPointerRows.answers (extra:=extra) (arms:=arms) raw locate V providers shared i os x T cap).
  { intros i os x Build Member On.
    destruct (PortableStart.supply raw locate V providers marks T shared v i os x Valid Objects Held Build Member On) as [Site Load].
    exact (conj Site (conj Load (conj (Clear i os x Build Member On) (Reply i os x Build Member On)))). }
  assert (Checks : PacketFixed.checks_with (snapshot:=loader) (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first).
  { right. exists read. split; [exact (LocalRule.raw_call raw units relocate V providers)|]. split; [exact Admission|]. split.
    - intros i os x Build Member On. pose proof (proj1 (Sites i os x Build Member On)) as Site.
      unfold PortableStart.caller,OutsideCheck.check in Site. apply andb_true_iff in Site as [_ Test].
      exists T,(OutsideCheck.outside raw locate V providers T shared i). exact (conj Low Test).
    - intro i. split; [|exact (RemoteFixedSite.stable_loaded raw V providers T request ptr v Held More i)].
      destruct nested.
      + apply andb_true_iff in Dispatch as [Load _]. exists false.
        exact (proj1 (proj1 (andb_true_iff _ _) (proj1 (forallb_forall _ _) Load i (Ownership.full _ i)))).
      + exists true. exact (proj1 (RemoteFixedSite.ready raw locate V providers T request ptr v Dispatch Held More i)). }
  refine (ColdSelect.standard (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide plain marks
    start first T data hs storage frames gs Linked Services Named Grants Supply _ _ _ _ _).
  - exact (ColdDynamic.dynamic (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks
      start first T data hs storage frames gs Linked Services shared Named Checks
      (fun _ _ _ _ => PointerRuntime.on_stack_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first Stack)
      Frames (PacketPointerRows.checked_current (extra:=extra) (arms:=arms) raw locate V providers marks shared T read Reg Low Sites)
      eq_refl (conj Good Pass) (LocalStartup.sound raw units relocate V providers v LocalTest Preserve)).
  - refine (ColdFixedExternal.external (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide plain marks
      start first T data hs storage frames gs Linked Services (JointCallProof.free (extra:=extra) raw locate units relocate V providers library marks)
      _ (JointCallProof.redirect (extra:=extra) raw locate units relocate V providers library marks) Named Supply Fixed).
    intros i D c l site xs o t. exact (LiveReturn.pop (extra:=extra) raw V providers i D c l site xs o t Targets).
  - exact (ColdOrdinaryGetter.getter (extra:=extra) (arms:=arms) raw locate units relocate V providers library marks
      start first T data hs storage frames gs Linked Services Good Supply).
  - exact (ColdAdapterCases.cases (extra:=extra) (arms:=arms) raw locate units relocate V providers library marks
      start first T data hs storage frames gs Linked Services Named Adapter).
  - exact (ColdBuffered.packet (extra:=extra) (arms:=arms) raw locate units relocate V providers library marks
      start first T data hs storage frames gs Linked Services Named Buffered).
Qed.
End Image.
