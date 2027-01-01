(** A running function remembers what it received on entry and what
    it owes its caller on return. A getter can instead visit another
    file for a sequence of steps that makes no further calls across files. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File
  Located LocatedAllocation Gimso SelectTerms SelectRuntime SelectCrossEdge FunctionImage ImageViews ImageExtended FileCuts SelectDriver.
From Backend Require BufferedOrigin DirectManifest NextChoice Push Spine FixedActivation SharedExit SelectReturn ImagePolicy
  DirectInventory NativeEntry PacketRoot DirectGrants StackWindow ImageHistory BufferEntry Joint LinkedIR.
From Backend Require Import Amd64Word SelectRep SelectImport.
From Backend Require SelectIndirectLink GenericMiss Hit SelectReservation.
From Backend Require PushPlan JointPolicy DirectArms GetterCut.
Import ListNotations.
Local Open Scope string_scope.
From Backend Require PrivateHeap ColdRequest.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Definition test count := Fin.t count -> list (list (list line)) -> plan_item -> bool.
Section Image.
Context {count:nat}.
Variable ptr : test count.
Local Abbreviation id := (Fin.t count).
Local Abbreviation binding := BufferedOrigin.binding.
Local Abbreviation frames := (list (@suspended count * binding)).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable start : id.
Variable first : function_call.
Let owners := DirectManifest.owner providers.
Let files := NextChoice.image raw owners V.
Let L := NextChoice.links files owners.
Let why loader := explains_with (extra:=extra) (loader:=loader) files locate units relocate V L start first.
Let actual := PushPlan.actual (extra:=extra) raw V providers.
Let prefix := ImagePolicy.prefix files locate relocate.
Let crossing := Push.crossing files locate relocate start first (BufferedOrigin.lender first).
Let replay := ImageHistory.replay files locate relocate.
Definition initial i c how l := exists fr st fuel,
  (fuel < 0)%Z /\ BufferedOrigin.entry_frame how (call_function c) (call_arguments c) = Some fr /\
  loaded (lo_place (layout_of (program (files i))) (call_function c)) (fr_env fr) st /\
  l = mkLConfig (Located.placed fr st) [] (call_memory c) fuel.
Definition cut i D := DirectArms.cut (extra:=extra) raw V providers i D (initial i).
Definition entry_with {loader} i D c how := let A := files i in let w := active_world V i D in
  NativeEntry.called_at_with (extra:=extra) (loader:=loader) files locate units relocate V L start first i D c how /\
  entry_account files V L first i c how /\ FixedActivation.entry w A c how /\
  honest w (rt A) /\ returns_outside (addr A) c /\ DirectInventory.anchor w first c /\
  DirectGrants.frame first (call_machine c) /\ PacketRoot.stack_space w (BufferedOrigin.lender c) /\ StackWindow.within (BufferedOrigin.lender first) (BufferedOrigin.lender c) /\
  (PacketRoot.adapter c = true -> FunctionImage.adapter_link w A (call_function c)) /\
  PrivateHeap.registered extra (call_memory c).
Definition entry := @entry_with None.
Section Indexed.
Variable evidence : @suspended count -> binding -> id -> id -> footprint -> function_call -> binding -> machine -> Prop.
Definition finish_by (exit : FileCall.exit_contract) (rest:frames) i D c how := forall v,
  (exists o m, exit c (Returned (SelectReturn.caller_pc (call_machine c))) v o m) ->
  match locate (SelectReturn.caller_pc (call_machine c)) with
  | Some (j,q) => StackWindow.full (BufferedOrigin.lender first) v -> Spine.matched evidence rest i i D c how j q v
  | None => rest = [] /\ SelectReturn.caller_pc (call_machine c) = SelectReturn.caller_pc (call_machine first)
  end.
(** A call extends the caller's actual history. The loader snapshot
    stays fixed across both the prefix and the newly suspended frame. *)
Definition offer_with {loader} i D j q how c p (x:line) u (accept:machine -> Prop) :=
  forall log rest v, crossing log i p u j q v -> nth_error (code (files i)) p = Some x ->
  why loader log rest i i D c how -> entry_with (loader:=loader) i D c how -> prefix i c p u ->
  exists receive who d child bound, let frame := Suspend i (S p) D c receive in
    why loader (into i p u j q::log) ((frame,how)::rest) j who d child bound /\
    forall t, receive t -> evidence frame how j who d child bound t -> StackWindow.full (BufferedOrigin.lender first) t ->
      replay i p u i (S p) t -> accept t.
Definition offer_by := @offer_with None.
Definition form i D j q x u := let w := active_world V i D in
  (exists s, x = ins0 "call" [sym s]) \/ (exists s, x = ins0 "call" [plt s]) \/
  (x = SelectIndirectLink.generic_line /\ exists n b, table (files i) n = Some b /\
    function_lower w n = Some (get_reg S64 RSI u) /\ fast_object w n = None /\
    symbol_name b = impl_symbol 0 (name_text n) /\ label_pc (code (files j)) (symbol_name b) = Some q).
(** The same checked signature determines the packet size and the possible callees.
    A different explanation of the same machine call must respect that size. *)
Definition checked i u := exists owner names d args tag,
  Hit.agreement files owner V i L /\ Hit.complete V i names /\
  Hit.check files owner V locate i true names d args = true /\ Abi.call_signature d args = Some tag /\
  word_at u (get_reg S64 RSI u + function_object_signature) = tag /\
  (limit u <= stack u + SelectReservation.reservation (Abi.fast_args args))%Z.

(** The caller records the instruction it reached and the space for
    its return address. On a tag match it also records the checked
    signature. On a miss the adapter must differ from a named call. *)
Definition window i j q p l u := exists os x off, let A := files i in let md := program A in
  Amd64Compiled.force_pieces (Regs.module_code_allocated md) = Some os /\ In x (items md) /\ ptr i os x = true /\
  p = (SelectDriver.start os x + off)%nat /\ nth_error (emitted x) off = Some l /\
  nth_error (code A) p = Some l /\ pushable files i p u /\ unique_line files locate i (S p) /\
  ((l = fast_line /\ checked i u /\
      (forall out, nth_error (code A) (S p) <> Some (ins0 "jmp" [sym out]))) \/
   (l = SelectIndirectLink.generic_line /\ GenericMiss.no_named_generic_row files V i u j q)).
Definition physical i D j q how c p x u := (form i D j q x u \/ window i j q p x u) /\
  (forall n, helper_form x = ins0 "call" [plt (getter_symbol (name_text n))] ->
    GetterCut.physical raw locate relocate V providers i D j q how c p x u) /\
  (x = fast_line \/ x = SelectIndirectLink.generic_line -> unique_line files locate i (S p)).
Section History.
Context {loader : option ColdRequest.snapshot}.
Definition selected_with i D j q how c p x u accept :=
  physical i D j q how c p x u /\ offer_with (loader:=loader) i D j q how c p x u accept.
Definition remote_with i D how c p x u accept := exists j q,
  foreign files locate relocate i x u = Some (j,q) /\ pushable files i p u /\ selected_with i D j q how c p x u accept.
Definition policy_with i D := JointPolicy.Policy raw locate relocate V providers i
  (fun _ _ _ _ _ _ => False) (remote_with i D) (selected_with i D) (fun _ _ _ _ _ _ => iff_refl _).
End History.
Definition selected_by := @selected_with None.
Definition remote_by := @remote_with None.
Definition policy_by := @policy_with None.
End Indexed.
Definition finish rest i D c := finish_by actual (SharedExit.at_label (extra:=extra) raw V providers i D c) rest i D c.
Definition offer := offer_by actual.
Definition selected := selected_by actual.
Definition remote := remote_by actual.
Definition policy := policy_by actual.
Definition request i D how := JointPolicy.request (private:=extra) raw locate units relocate V providers i D how (policy i D).
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Definition mode i D how := JointPolicy.mode (private:=extra) raw locate units relocate V providers i D how (policy i D) Linked (Services i).
Definition cur_by evidence (exit : FileCall.exit_contract) i D c how := JointPolicy.cursor (private:=extra) raw locate units relocate V providers i D how (policy_by evidence i D)
  Linked (Services i) c (fun _ => BufferEntry.owned) (fun _ => exit) (initial i c).
Definition cur i D c := cur_by actual (SharedExit.at_label (extra:=extra) raw V providers i D c) i D c.
Definition body rest i D c how p u := entry i D c how /\ finish rest i D c how /\ cur i D c how p u.
Definition visit_by evidence rest i caller D c how p u := exists state : nat -> machine -> Prop, state p u /\
  forall r t, state r t ->
    (StackWindow.full (BufferedOrigin.lender first) t -> Spine.observe (extra:=extra) files locate relocate L first (BufferedOrigin.lender first) evidence rest i caller D c how r t) /\
    (forall n, nth_error (code (files i)) r = Some (Label (LSym n)) -> state (S r) t) /\
    forall op suf args h j q change v, nth_error (code (files i)) r = Some (Ins op suf args) ->
      FunctionImage.step files locate relocate i r h (Ins op suf args) t = Some (next j q change,v) ->
      match change with None => j=i /\ state q v | Some (into _ _ _ _ _) => False | Some (back _ _ _ _) => True end.
Definition visit := visit_by actual.
Definition inv := PushPlan.invariant raw locate relocate V providers first body visit.
Definition Choose := PushPlan.Choose (extra:=extra) raw locate units relocate V providers start first body visit.
Definition Every := PushPlan.Every (extra:=extra) raw locate units relocate V providers start first body visit.
Definition select := forall i D c how p, entry i D c how ->
  label_pc (code (files i)) (call_label c) = Some p -> cur i D c how p (call_machine c).
End Image.
End PrivateRoots.
