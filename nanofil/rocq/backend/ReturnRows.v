(** A caller needs to know which changes to memory it can accept when
    the callee returns. These obligations cover direct calls, packets
    and visits to a getter in another file.
    This file states the obligations and proves none of them. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRep SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews ImageExtended Located FileCuts.
From Backend Require BufferedOrigin BufferedGetter DirectManifest NextChoice PacketDriver SelectReturn
  LinkedRows LinkedIR SelectFramedSafety SelectCrossProtect PacketRoot SelectLibrary History StackWindow
  ImagePolicy Push Joint PacketManifest.
From Backend Require JointInvariant GetterCut SharedExit.
Import ListNotations.
Local Open Scope string_scope.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Rows.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable start : id.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let E := LinkedIR.E_link_roots extra L.
Let reached loader := JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first.
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Variable how : BufferedOrigin.binding.
Let A := files i.
Let w := active_world V i D.
Definition paid site xs m o t := LinkedIR.accepted E (env A) site xs m o t /\ History.paid w m t.
Definition returned j d child v := exists o last,
  PacketDriver.result (extra:=extra) raw V providers j d child child (Returned (SelectReturn.caller_pc (call_machine child))) v o last.
Definition returned_by effect j d child v := exists o last,
  SharedExit.at_label_by (ir_runs effect) effect (active_world V j d) (env (files j)) child child
    (Returned (SelectReturn.caller_pc (call_machine child))) v o last.
Definition direct_with {loader} effect :=
  forall j q p u site b xs m F thread d name v,
  let k := address_of (addr A) (S p) in let child := invoke b xs m u k in
  LinkedRows.environments L -> reached loader i D c how -> reached loader j d child BufferedOrigin.ordinary ->
  overrides files units i name j q -> direct_route L A (files j) site b q ->
  (direct_ask w A c site b xs m p u F thread d name \/
    (BufferedOrigin.buffered c = true /\ BufferedOrigin.direct_ask w A c how site b xs m p u F thread d name)) ->
  returned_by effect j d child v -> StackWindow.full (BufferedOrigin.lender first) v ->
  SelectCrossProtect.slots_at (BufferedOrigin.lender c) v /\ exists o t,
    SelectFramedSafety.delivered_open_with effect F (rebind w d) (env (files j)) child k v o t /\
    LinkedIR.accepted effect (env A) site xs m o t /\ History.paid w m t.
Definition direct_by := @direct_with None.
Definition Direct := direct_by E.
Definition packet_with {loader} effect := forall j q p u site b xs m F thread d r v,
  let k := address_of (addr A) (S p) in let child := invoke b xs m u k in
  LinkedRows.environments L -> PacketManifest.providers_ok raw units V providers locate relocate = true ->
  reached loader i D c how -> reached loader j d child BufferedOrigin.ordinary ->
  getter_route files locate i j r (site_name site) -> defines_packet (files j) site -> generic_route L A (files j) site b q ->
  (SelectLibrary.generic_ask w (program A) (addr A) (table A) c site b xs m p u F thread d \/
    (BufferedOrigin.buffered c = true /\ BufferedOrigin.generic_ask w (program A) (addr A) (table A) c how site b xs m p u F thread d)) ->
  returned_by effect j d child v -> StackWindow.full (BufferedOrigin.lender first) v ->
  SelectCrossProtect.slots_at (BufferedOrigin.lender c) v /\ exists o t,
    PacketRoot.packet_delivery effect (fun K => SelectFramedSafety.returned_slots (rebind w d) F child v K t)
      F (rebind w d) (env (files j)) child k v o t /\ LinkedIR.accepted effect (env A) site xs m o t /\ History.paid w m t.
Definition packet_by := @packet_with None.
Definition Packet := packet_by E.
Definition requested j n x u receive := getter_request files w c i j n x u receive \/
  (x = ins0 "call" [plt (getter_symbol (name_text n))] /\ BufferedGetter.request files w c how i j n u receive).
Definition Offer := forall j q p x u n receive,
  getter_route files locate i j q n -> helper_form x = ins0 "call" [plt (getter_symbol (name_text n))] ->
  requested j n x u receive -> JointInvariant.offer (extra:=extra) raw locate units relocate V providers start first i D j q how c p x u receive.
Definition Visit_with {loader} := forall log rest j q p x u n receive v,
  built A -> built (files j) -> reached loader i D c how -> ImagePolicy.prefix files locate relocate i c p u ->
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  nth_error (code A) p = Some x -> foreign files locate relocate i x u = Some (j,q) -> pushable files i p u ->
  GetterCut.physical raw locate relocate V providers i D j q how c p x u ->
  getter_route files locate i j q n -> helper_form x = ins0 "call" [plt (getter_symbol (name_text n))] ->
  requested j n x u receive ->
  JointInvariant.visit (extra:=extra) raw locate relocate V providers first ((Suspend i (S p) D c receive,how)::rest) j i D c how q v.
Definition Visit := @Visit_with None.
End Rows.
End PrivateRoots.
