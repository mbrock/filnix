(** Each kind of call must preserve the same account of the suspended
    callers. We state the obligations together so that the proof for
    one kind can use the return guarantee for another.
    This file states the obligations and proves none of them. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRuntime SelectRep SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require BufferedOrigin DirectManifest NextChoice Push Spine StackWindow Joint NativeEntry
  DirectGrants PacketRoot LibraryOffer ImagePolicy SelectReturn.
From Backend Require PacketManifest DirectEntry Ownership LinkedRows LocalNested LinkedIR History Located.
From Backend Require PushPlan JointInvariant JointLocalCalls LiveReturn SelectSignatures ReturnRows.
Module Returns := ReturnRows.
Module Library := SelectSignatures.
Module Shapes := JointLocalCalls.
Module Locals := LiveReturn.
Module Cursor := JointInvariant.
Import ListNotations.
Section Signature.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Local Abbreviation binding := BufferedOrigin.binding.
Local Abbreviation stack := (list (@suspended count * binding)).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable protected_leaf : id -> bool.
Variable start : id.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let D0 := registered_frame (at_file V start).
Let checked := Joint.JointChecked raw units V providers locate relocate library provide protected_leaf.
Definition Protected := checked = true -> PacketManifest.providers_ok raw units V providers locate relocate = true ->
  (forall i, built (files i)) -> forall i, needs files L i -> protected_leaf i = false.
Definition RootAccount := Joint.LocalRoot raw V providers start first ->
  ready (at_file V start) (program (files start)) first -> globals files V (call_memory first) ->
  entry_account files V L first start first BufferedOrigin.ordinary.
Definition Views := Joint.LocalRoot raw V providers start first -> forall i, view_laws files V i.
Definition Initial p := label_pc (code (files start)) (call_label first) = Some p /\
  NativeEntry.called_at files locate units relocate V L start first start D0 first BufferedOrigin.ordinary /\
  PushPlan.body_point raw locate relocate V providers first [] start first BufferedOrigin.ordinary p (call_machine first) /\
  entry_account files V L first start first BufferedOrigin.ordinary /\
  BufferedOrigin.source (active_world V start D0) (program (files start)) first BufferedOrigin.ordinary /\
  DirectGrants.frame first (call_machine first) /\ StackWindow.full first (call_machine first).
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Definition body := Cursor.body raw locate units relocate V providers start first Linked Services.
Definition visit := Cursor.visit raw locate relocate V providers first.
Let inv := PushPlan.invariant raw locate relocate V providers first body visit.
Let actual := PushPlan.actual raw V providers.
Definition Begin := forall p, Initial p -> body [] start D0 first BufferedOrigin.ordinary p (call_machine first).
Definition Audit := forall rest i caller D c how p u, inv rest i caller D c how p u ->
  StackWindow.full first u -> Spine.observe files locate relocate L first actual rest i caller D c how p u.
Definition LabelStep := forall rest i caller D c how p u n, inv rest i caller D c how p u ->
  nth_error (code (files i)) p = Some (Label (LSym n)) -> inv rest i caller D c how (S p) u.
Definition Inside := forall rest i caller D c how p u op suf args h q v, inv rest i caller D c how p u ->
  nth_error (code (files i)) p = Some (Ins op suf args) ->
  step files locate relocate i p h (Ins op suf args) u = Some (next i q None,v) -> inv rest i caller D c how q v.
Definition Choose := PushPlan.Choose raw locate units relocate V providers start first body visit.
Definition Every := PushPlan.Every raw locate units relocate V providers start first body visit.
Definition Gates :=
  (forall i, built (files i)) /\ placed files locate units relocate /\ LinkedRows.environments L /\
  LocalNested.targets files L /\ (forall i, view_laws files V i) /\
  PacketManifest.providers_ok raw units V providers locate relocate = true /\
  forallb (fun i => DirectEntry.check V first i (program (files i))) (Ownership.enumerate count) = true /\
  checked = true /\ DirectGrants.guarded_grants files V first locate relocate /\
  Joint.PacketLoad raw V providers locate relocate /\
  Joint.RuntimeAtChild raw units V providers locate relocate start first /\
  Joint.Supply raw units V providers locate relocate library provide protected_leaf start first /\
  (forall i, needs files L i -> protected_leaf i = false) /\
  (forall i, ge_free (env (files i)) = Memory.free_res).
Definition DReturn := forall i D c how, Returns.Direct raw locate units relocate V providers start first i D c how.
Definition PReturn := forall i D c how, Returns.Packet raw locate units relocate V providers start first i D c how.
Definition GetOffer := forall i D c how, Returns.Offer raw locate units relocate V providers start first i D c how.
Definition GetVisit := forall i D c how, Returns.Visit raw locate units relocate V providers start first i D c how.
Definition Pop := forall i D c l site xs o t, Locals.suspended raw V providers i D c l site xs ->
  LinkedIR.accepted (LinkedIR.E_link L) (env (files i)) site xs (Located.lc_mem l) o t ->
  History.paid (active_world V i D) (Located.lc_mem l) t -> Joint.receipt raw V providers i D l site xs o t.
Definition Named := forall i D c how, Library.Named raw locate units relocate V providers start first i D c how.
Definition Entries := forall i D c how, Library.Entries raw locate units relocate V providers start first Linked Services i D c how.
Definition Thunk := forall i D c how, Library.Thunk raw locate units relocate V providers library protected_leaf start first Linked Services i D c how.
Definition Generic := forall i D c how, Library.Generic raw locate units relocate V providers library protected_leaf start first Linked Services i D c how.
Definition Redirect := forall i D c how, Shapes.RedirectStep raw units V providers locate relocate library protected_leaf i D c how.
Definition Free := forall i D c how, Shapes.FreeStep raw units V providers locate relocate library protected_leaf i D c how.
Definition Helpers := forall i D c, Shapes.Helpers raw V providers locate relocate first i D c.
Definition Exclude := forall i D c how, Shapes.Exclude raw V providers locate relocate first i D c how inv.
Definition Select := Cursor.select raw locate units relocate V providers start first Linked Services.
Definition Remaining := forall log i p u j q v rest D c how,
  Push.crossing files locate relocate start first log i p u j q v ->
  explains_extended files locate units relocate V L start first log rest i i D c how -> inv rest i i D c how p u ->
  Push.override files units V L first inv i p u j q v rest D c how /\
  Push.buffered files locate units V L first inv i p u j q v rest D c how /\
  Push.getter files locate V inv i p u j q v rest D c how /\
  Push.buffered_getter files locate V inv i p u j q v rest D c how /\
  exists l, nth_error (code (files i)) p = Some l /\ Shapes.form raw V providers locate relocate i D p u j q l.
Definition Families :=
  Protected /\ (Gates -> DReturn) /\ (Gates -> PReturn) /\ (Gates -> GetOffer) /\ (Gates -> GetVisit) /\
  (Gates -> Redirect) /\ (Gates -> Free) /\ (Gates -> Helpers) /\ (Gates -> Exclude) /\
  (Gates -> Thunk) /\ (Gates -> Generic) /\ (Gates -> PReturn -> Pop -> Named) /\
  (Gates -> DReturn -> Pop -> Named -> GetOffer -> Redirect -> Free -> Helpers -> Thunk -> Generic -> Select) /\
  (Gates -> Select -> PReturn -> Entries) /\ (Gates -> Select -> DReturn -> PReturn -> GetVisit -> Remaining) /\
  (Gates -> Audit) /\ (Gates -> LabelStep) /\ (Gates -> Inside) /\ (Gates -> Choose).
Definition Adapter := (forall i, StackWindow.keeps first (rt (files i))) ->
  Joint.LocalRoot raw V providers start first -> ready (at_file V start) (program (files start)) first ->
  globals files V (call_memory first) -> Begin -> Audit -> LabelStep -> Inside -> Choose -> Every ->
  safe_extended files locate units relocate V L start first.
End Signature.
