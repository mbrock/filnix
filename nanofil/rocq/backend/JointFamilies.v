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
From Backend Require Import SelectImport FileCuts.
From Backend Require Import Plan Layout Regs SelectDriver.
From Backend Require Rows Indirect MarkRoute MarkCall.
From Backend Require FixedActivation PointerBinding.
Module Returns := ReturnRows.
Module Library := SelectSignatures.
Module Shapes := JointLocalCalls.
Module Locals := LiveReturn.
Module Cursor := JointInvariant.
Import ListNotations.
Definition test := JointInvariant.test.
Record tests count := Tests { local : test count; ptr : test count; abort : Indirect.decoder }.
Arguments local {count} _.
Arguments ptr {count} _.
Arguments abort {count} _.
Definition dyn {count} (arms:tests count) : test count := fun i os x => local arms i os x || ptr arms i os x.
Definition disabled {count} := Tests count Joint.disabled Joint.disabled (fun _ _ _ => False).
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Signature.
Context {count:nat}.
Variable arms : tests count.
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
Let checked := Joint.checked_with raw units V providers locate relocate library provide protected_leaf (dyn arms) (local arms).
(** Only a fixed function that entered through its packet adapter may
    carry a packet binding. The history proves this for suspended
    callers as well as the current call. *)
Definition binding_ok := forall i D c how, NativeEntry.called_at_roots (extra:=extra) files locate units relocate V L start first i D c how ->
  BufferedOrigin.fixed_buffer c = false -> how = BufferedOrigin.ordinary.
Definition restrictions := forall i os n d args a idx p f pl rc ord eb off, MarkCall.actions n (Call d (Global n) args) a ->
  find_direct n (program (files i)) = None ->
  dyn arms i os (Item p f pl rc (Instruction ord eb off (EPlain idx (PAbi a)))) = false.
Definition checked_calls := checked = true /\ restrictions.
(** The local test must leave pointer dispatches to the pointer test.
    Outside adapters preserve the same private roots as the linked image. *)
Definition conditions := checked_calls /\ PointerPlan.named_only (local arms) /\ MarkRoute.routed raw V providers protected_leaf (dyn arms) /\
  (forall i os x, local arms i os x = true -> ptr arms i os x = false) /\
  Indirect.requires_roots raw locate V providers extra protected_leaf (abort arms) (ptr arms).
Definition Protected := checked = true -> PacketManifest.providers_ok raw units V providers locate relocate = true ->
  (forall i, built (files i)) -> forall i, needs files L i -> protected_leaf i = false.
Definition RootAccount := Joint.LocalRoot raw V providers start first ->
  FixedActivation.admission (at_file V start) (files start) first -> globals files V (call_memory first) ->
  entry_account files V L first start first BufferedOrigin.ordinary.
Definition Views := Joint.LocalRoot raw V providers start first -> forall i, view_laws files V i.
Definition Initial p := label_pc (code (files start)) (call_label first) = Some p /\
  NativeEntry.called_at_roots (extra:=extra) files locate units relocate V L start first start D0 first BufferedOrigin.ordinary /\
  PushPlan.body_point raw locate relocate V providers first [] start first BufferedOrigin.ordinary p (call_machine first) /\
  entry_account files V L first start first BufferedOrigin.ordinary /\
  FixedActivation.entry (active_world V start D0) (files start) first BufferedOrigin.ordinary /\
  DirectGrants.frame first (call_machine first) /\ StackWindow.full (BufferedOrigin.lender first) (call_machine first).
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Section CursorProof.
Variable pointer : test count.
Definition body := Cursor.body (extra:=extra) pointer raw locate units relocate V providers start first Linked Services.
Definition visit := Cursor.visit (extra:=extra) raw locate relocate V providers first.
Let inv := PushPlan.invariant raw locate relocate V providers first body visit.
Let actual := PushPlan.actual (extra:=extra) raw V providers.
Definition Begin := forall p, Initial p -> body [] start D0 first BufferedOrigin.ordinary p (call_machine first).
Definition Audit := forall rest i caller D c how p u, inv rest i caller D c how p u ->
  StackWindow.full (BufferedOrigin.lender first) u -> Spine.observe (extra:=extra) files locate relocate L first (BufferedOrigin.lender first) actual rest i caller D c how p u.
Definition LabelStep := forall rest i caller D c how p u n, inv rest i caller D c how p u ->
  nth_error (code (files i)) p = Some (Label (LSym n)) -> inv rest i caller D c how (S p) u.
Definition Inside := forall rest i caller D c how p u op suf args h q v, inv rest i caller D c how p u ->
  nth_error (code (files i)) p = Some (Ins op suf args) ->
  step files locate relocate i p h (Ins op suf args) u = Some (next i q None,v) -> inv rest i caller D c how q v.
Definition Choose := PushPlan.Choose (extra:=extra) raw locate units relocate V providers start first body visit.
Definition Every := PushPlan.Every (extra:=extra) raw locate units relocate V providers start first body visit.
(** The fixed adapter can call another file before returning through
    its own epilogue. The caller keeps its binding across both kinds
    of named call. The cursor and the two entry rules share that binding. *)
Let reached loader := Cursor.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first.
Let entry := reached None.
Let why loader := explains_with (extra:=extra) (loader:=loader) files locate units relocate V L start first.
Definition DirectRow_with {loader} i D c how :=
  forall p u j q site b xs m F thread d name,
  let A := files i in let B := files j in let w := active_world V i D in
  let k := address_of (addr A) (S p) in let child := invoke b xs m u k in
  reached loader i D c how -> pushable files i p u -> overrides files units i name j q ->
  direct_route L A B site b q ->
  (direct_ask w A c site b xs m p u F thread d name \/
   (BufferedOrigin.buffered c = true /\ BufferedOrigin.direct_ask w A c how site b xs m p u F thread d name)) ->
  child_account files V L first extra j child BufferedOrigin.ordinary ->
  NativeEntry.called_at_with (extra:=extra) (loader:=loader) files locate units relocate V L start first j d child BufferedOrigin.ordinary ->
  SelectReturn.caller_pc (call_machine child) = k /\ locate k = Some (i,S p) /\
  reached loader j d child BufferedOrigin.ordinary.
Definition DirectRow := @DirectRow_with None.
Definition PacketRow_with {loader} i D c how := forall log p u j q v rest site b xs m F thread d r,
  let A := files i in let B := files j in let w := active_world V i D in
  let k := address_of (addr A) (S p) in let child := invoke b xs m u k in
  let receive := generic_receives_roots L extra A B w d F child k site xs m in
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v -> why loader log rest i i D c how -> reached loader i D c how ->
  BufferedOrigin.generic_ask w (program A) (addr A) (table A) c how site b xs m p u F thread d ->
  getter_route files locate i j r (site_name site) -> defines_packet B site -> generic_route L A B site b q ->
  unique_line files locate i (S p) -> child_account files V L first extra j child BufferedOrigin.ordinary ->
  v = call_machine child /\ SelectReturn.caller_pc (call_machine child) = k /\
  why loader (into i p u j q::log) ((Suspend i (S p) D c receive,how)::rest) j j d child BufferedOrigin.ordinary /\
  reached loader j d child BufferedOrigin.ordinary.
Definition PacketRow := @PacketRow_with None.
Definition FixedRows := forall i D c how,
  NativeEntry.called_at_roots (extra:=extra) files locate units relocate V L start first i D c how ->
  BufferedOrigin.fixed_buffer c = true ->
  (forall linked services p, entry i D c how -> label_pc (code (files i)) (call_label c) = Some p ->
    Cursor.cur (extra:=extra) (ptr arms) raw locate units relocate V providers start first linked services i D c how p (call_machine c)) /\
  DirectRow i D c how /\ PacketRow i D c how.
(** A fixed adapter can make a named call before it returns. We need
    the image checks to prove that call without assuming the very
    cursor that will use the proof. The last conjunct supplies the
    cursor only after we have proved its instruction and child rules. *)
Definition gates_with (tail : Prop) :=
  (forall i, built (files i)) /\ placed files locate units relocate /\ LinkedRows.environments L /\
  LocalNested.targets files L /\ (forall i, view_laws files V i) /\
  PacketManifest.providers_ok raw units V providers locate relocate = true /\
  forallb (fun i => DirectEntry.check V first i (program (files i))) (Ownership.enumerate count) = true /\
  conditions /\ DirectGrants.guarded_grants files V first locate relocate /\
  Joint.PacketLoad raw V providers locate relocate /\
  Joint.RuntimeAtChild_roots (extra:=extra) raw units V providers locate relocate start first /\
  Joint.Supply_roots (extra:=extra) raw units V providers locate relocate library provide protected_leaf start first /\
  (forall i, needs files L i -> protected_leaf i = false) /\
  (forall i, ge_free (env (files i)) = Memory.free_res) /\ tail.
Definition BeforeRows := gates_with True.
Definition Gates := gates_with FixedRows.
Lemma before_rows : Gates -> BeforeRows.
Proof.
  intro Checks. do 14 (destruct Checks as [Fact Checks]; split; [exact Fact|clear Fact]). exact I.
Qed.
Lemma fixed_rows : Gates -> FixedRows.
Proof. intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rows). exact Rows. Qed.
Lemma bindings_before : BeforeRows -> binding_ok.
Proof.
  intros (_ & _ & _ & _ & _ & _ & _ & ([Pass _] & Local & _ & _ & Need) & _).
  exact (PointerBinding.ordinary (extra:=extra) raw units V providers locate relocate library provide protected_leaf
    (ptr arms) (local arms) (abort arms) Local Pass Need start first).
Qed.
Lemma bindings : Gates -> binding_ok.
Proof. intro G. exact (bindings_before (before_rows G)). Qed.
Definition DReturn := forall i D c how, Returns.Direct (extra:=extra) raw locate units relocate V providers start first i D c how.
Definition packet_return_with {loader} effect := forall i D c how,
  Returns.packet_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first i D c how effect.
Definition packet_return := @packet_return_with None.
Definition PReturn := packet_return (LinkedIR.E_link_roots extra L).
Definition GetOffer := forall i D c how, Returns.Offer (extra:=extra) raw locate units relocate V providers start first i D c how.
Definition GetVisit_with {loader} := forall i D c how, Returns.Visit_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first i D c how.
Definition GetVisit := @GetVisit_with None.
Definition Pop := forall i D c l site xs o t, Locals.suspended (extra:=extra) raw V providers i D c l site xs ->
  LinkedIR.accepted (LinkedIR.E_link_roots extra L) (env (files i)) site xs (Located.lc_mem l) o t ->
  History.paid (active_world V i D) (Located.lc_mem l) t -> Joint.receipt (extra:=extra) raw V providers i D l site xs o t.
Definition Named := forall i D c how, Library.Named (extra:=extra) raw locate units relocate V providers start first i D c how.
Definition Entries := forall i D c how, Library.Entries (extra:=extra) pointer raw locate units relocate V providers start first Linked Services i D c how.
Definition Thunk := forall i D c how, Library.Thunk (extra:=extra) pointer raw locate units relocate V providers library protected_leaf start first Linked Services i D c how.
Definition Generic := forall i D c how, Library.Generic (extra:=extra) pointer raw locate units relocate V providers library protected_leaf start first Linked Services i D c how.
Definition Redirect := forall i D c how, Shapes.RedirectStep (extra:=extra) raw units V providers locate relocate library protected_leaf i D c how.
Definition Free := forall i D c how, Shapes.FreeStep (extra:=extra) raw units V providers locate relocate library protected_leaf i D c how.
Definition Helpers := forall i D c, Shapes.Helpers raw V providers locate relocate first i D c.
Definition Exclude := forall i D c how, Shapes.Exclude (extra:=extra) raw V providers locate relocate first i D c how inv.
Definition Select := Cursor.select (extra:=extra) pointer raw locate units relocate V providers start first Linked Services.
Definition Foreign := forall log i p u j q v rest D c how l,
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  explains_extended_roots (extra:=extra) files locate units relocate V L start first log rest i i D c how -> inv rest i i D c how p u ->
  nth_error (code (files i)) p = Some l -> Cursor.window pointer raw locate V providers i j q p l u ->
  Push.handlers (extra:=extra) files locate units relocate V L first inv i p u j q v rest D c how.
Definition Remaining := forall log i p u j q v rest D c how,
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  explains_extended_roots (extra:=extra) files locate units relocate V L start first log rest i i D c how -> inv rest i i D c how p u ->
  forall l, nth_error (code (files i)) p = Some l -> Cursor.form raw V providers i D j q l u ->
  Push.override (extra:=extra) files units V L first inv i p u j q v rest D c how /\
  Push.buffered (extra:=extra) files locate units V L first inv i p u j q v rest D c how /\
  Push.getter files locate V inv i p u j q v rest D c how /\
  Push.buffered_getter files locate V inv i p u j q v rest D c how /\
  exists l, nth_error (code (files i)) p = Some l /\ Shapes.form (extra:=extra) raw V providers locate relocate i D p u j q l.
Definition Adapter := (forall i, StackWindow.keeps (BufferedOrigin.lender first) (rt (files i))) ->
  Joint.LocalRoot raw V providers start first -> FixedActivation.admission (at_file V start) (files start) first ->
  globals files V (call_memory first) -> Begin -> Audit -> LabelStep -> Inside -> Choose -> Every ->
  safe_extended_roots (extra:=extra) files locate units relocate V L start first.
End CursorProof.
Definition Families :=
  Gates -> DReturn -> Pop -> Named -> GetOffer -> Redirect -> Free -> Helpers -> Thunk (ptr arms) -> Generic (ptr arms) ->
  Rows.handles (extra:=extra) (ptr arms) raw locate units relocate V providers start first Linked Services (dyn arms) -> Select (ptr arms).
End Signature.
End PrivateRoots.
