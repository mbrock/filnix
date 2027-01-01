(** A variadic adapter runs on its private stack. A [[getter]] borrows
    the current frame, while a compiled call passes its arguments and
    memory to a new frame. Both paths keep the loader's snapshot. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Amd64Flow Amd64File SelectTerms SelectRuntime SelectCrossEdge FunctionImage ImageViews SelectRouting.
From Backend Require AdapterDispatchRows AdapterLocalGetter AdapterPointer AdapterWide RootSilent
  AdapterReturn AdapterLocal AdapterFree AdapterNamed Joint JointFamilies JointInvariant JointGetter
  JointPacketReceipt JointReceipt JointCallProof JointStaying LiveReturn SelectRun SendCut DirectGetter
  BufferedOrigin PacketRoot NextChoice DirectManifest LibraryOffer ColdRequest ColdChosen ColdAlternative
  ColdLinked ColdRows ColdCrossing ColdAdapterGetter ColdFixedHistory ColdReply Frozen ImageEnvironment.

Section Image.
Context {extra : list Values.ptr} {count:nat} {arms : JointFamilies.tests count}.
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
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Let E := ColdLinked.framed extra L.
Let ptr := JointFamilies.ptr arms.
Let loader := Some (ColdRequest.Snapshot T data hs storage frames gs).
Let provide := ColdAlternative.provided files locate relocate V T data hs storage frames gs.
Let plain := DirectGetter.provided files locate relocate V.
Let actual := ColdCrossing.actual (extra:=extra) raw locate relocate V providers.

(** The helper owes a frame only on a successful return at the
    granted instruction. The caller uses that reply before it moves
    the result to its allocated home. *)
Definition replies := forall i D c,
  JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first i D c BufferedOrigin.ordinary ->
  PacketRoot.adapter c = true -> forall kind, kind = Joint.thunk \/ kind = Joint.redirect -> forall x,
  In x (SelectDriver.items (program (files i))) ->
  Joint.choose_route raw units V providers locate relocate library marks i x = kind ->
  ColdReply.reply (extra:=extra) raw locate units relocate V providers library marks i D c BufferedOrigin.ordinary kind x.

Theorem cases Linked Services :
  SendCut.named_with (extra:=extra) (loader:=loader) (arms:=arms) raw V providers locate units relocate library provide marks start first ->
  replies -> ColdRows.cases (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide plain marks start first
    T data hs storage frames gs Linked Services.
Proof.
  intros G Reply i D c Test os A Entry Built a m Eq Policy.
  pose proof G as (Good & _ & _ & Targets & _ & _ & _ & Pass & _).
  pose proof Entry as (_ & _ & _ & Honest & _).
  pose proof (linked_origins _ _ Honest) as Origins.
  set (w := active_world V i D).
  split; [intro d; exact (AdapterPointer.pointer E w (program A) os a (env A) m c d Test Origins)|].
  split; [exact (AdapterWide.resume E w (program A) os a (env A) m c Test Origins Built)|].
  split; [exact (RootSilent.silent E w (program A) os a (env A) m c Test Built)|].
  split; [exact (AdapterDispatchRows.dispatch (extra:=extra) (E:=E) raw locate units relocate V providers start first i D c os a m (Good i) Test Entry Built)|].
  split; [exact (AdapterReturn.local_return (extra:=extra) (E:=E) raw locate units relocate V providers start first i D c os a m (Good i) Test Entry Built)|].
  split.
  { intros x l p u inner Site Cut Reach At Now Path Bank (Check & Supply & Carries).
    pose proof (ColdFixedHistory.history (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs i D BufferedOrigin.ordinary c Carries) as History.
    exact (ColdAdapterGetter.row (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs Linked Services i D c os a m ptr actual History
      Entry AdapterLocalGetter.local (Good i) Test Built Policy x l p u inner Site Cut Reach At Now Path Bank (conj Check Supply)). }
  split; [exact (AdapterLocal.local_call_with (extra:=extra) (E:=E) raw locate units relocate V providers library provide marks start first Linked i D c os a m G Test Entry Built (f_equal SelectRun.leaves Policy))|].
  split; [exact (AdapterFree.row_with (effect:=E) raw locate units relocate V providers i D c Linked Honest Test os a m Built Eq (f_equal SelectRun.leaves Policy))|].
  assert (Pop : JointFamilies.Pop (extra:=extra) raw V providers).
  { intros j d b l site xs o t. exact (LiveReturn.pop (extra:=extra) raw V providers j d b l site xs o t Targets). }
  assert (Exit : SendCut.ordinary_by raw V providers E actual).
  { intros frame prev j d child t Done. exact (Done eq_refl). }
  pose proof (ColdChosen.previous (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs i D ptr actual BufferedOrigin.ordinary) as Promote.
  intros x l p u inner Site Cut Reach At Now Path Bank Named.
  refine (AdapterNamed.row_by (extra:=extra) (arms:=arms) (loader:=loader) raw locate units relocate V providers i D c library provide marks start first Linked Services Pop
    (JointStaying.Generic (extra:=extra) raw locate units relocate V providers library marks start first Linked Services)
    true actual (ColdChosen.policy (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs i D ptr actual) Promote actual
    (JointGetter.give_chosen (extra:=extra) raw units V providers locate relocate start first true actual)
    (fun pc n v accept => Promote c pc _ v accept) G E (ColdLinked.linked extra L) (fun _ _ _ _ _ _ h => h) (fun _ => eq_refl)
    (JointCallProof.redirect (extra:=extra) raw locate units relocate V providers library marks)
    (JointStaying.Thunk (extra:=extra) raw locate units relocate V providers library marks start first Linked Services) Exit
    (JointReceipt.framed_with (extra:=extra) raw locate units relocate V providers start first)
    (JointPacketReceipt.framed_with (extra:=extra) raw locate units relocate V providers library provide marks start first Good Pass)
    Entry Test os a m Built Eq Policy x l p u inner Site Cut Reach At Now Path Bank (conj Named (or_intror (or_intror _)))).
  split; [exact (Reply i D c Entry Test Joint.thunk (or_introl eq_refl) x (proj1 Site))|
    exact (Reply i D c Entry Test Joint.redirect (or_intror eq_refl) x (proj1 Site))].
Qed.
End Image.
