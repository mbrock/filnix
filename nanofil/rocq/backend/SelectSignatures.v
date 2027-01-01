(** An indirect call can run a library routine in the current file or
    enter a compiled function in another file. The two cases require
    different proofs that the caller can resume.
    This file states the obligations and proves none of them. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Machine Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File
  Located Gimso SelectTerms SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews ImageExtended SelectDriver.
From Backend Require BufferedOrigin DirectManifest NextChoice Push SelectFile Joint LinkedIR GenericMiss SelectIndirectLink
  LibraryChoice LibraryGeneric LibraryMixed DeliveryDesign SelectLibrary ImageRedirect LibraryOffer SelectCrossProtect.
From Backend Require JointInvariant ColdProduce.
Import ListNotations.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Rows.
Context {count:nat}.
Variable pointer : JointInvariant.test count.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable below : id -> bool.
Variable start : id.
Variable first : function_call.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let body := JointInvariant.body (extra:=extra) pointer raw locate units relocate V providers start first Linked Services.
Let inv := JointInvariant.inv (extra:=extra) pointer raw locate units relocate V providers start first Linked Services.
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Variable how : BufferedOrigin.binding.
Let A := files i.
Let w := active_world V i D.
Let mode := JointInvariant.mode (extra:=extra) pointer raw locate units relocate V providers start first Linked Services i D how.
Definition local_step p line u service (accept : machine -> Prop) :=
  foreign files locate relocate i line u = None /\ outside_call files locate relocate i line = None /\
  SelectRouting.stays mode line u /\ forall h,
  let run := file_step (addr A) h p line u in
  (exists v, run = Some (Go (S p),v) /\ accept v) \/
  (exists why, run = Some (Halt (RuntimeStop service why),u) /\ SelectFile.runtime_exception (RuntimeStop service why) u).
Definition grant x kind site := Joint.choose_route raw units V providers locate relocate library below i x = kind /\
  Joint.grant_roots (extra:=extra) raw units V providers locate relocate library below i D c how x /\
  exists sig, ImageRedirect.request x = Some (site_name site,sig,site_result site,site_args site).
Definition Thunk := forall x site b xs m p u F thread d,
  let k := address_of (addr A) (S p) in let inner := invoke b xs m u k in
  grant x Joint.thunk site ->
  DeliveryDesign.entry w (addr A) (env A) (LibraryChoice.named library i (site_name site)) (program A) c how site b xs m k u F ->
  registered_at w thread inner F d -> accessible S64 (get_reg S64 RSI u) u = true ->
  (exists r, library i (site_name site) = Some r /\ word_at u (get_reg S64 RSI u) = LibraryMixed.destination r) ->
  local_step p fast_line u (symbol_name b) (DeliveryDesign.receive (extra:=extra) w (env A) site xs m F d inner k).
Definition Generic := forall x site b xs m p u F thread d r obj key,
  let k := address_of (addr A) (S p) in let inner := invoke b xs m u k in
  grant x Joint.generic site -> tied c how -> library i (site_name site) = Some r ->
  function_lower w (site_name site) = Some obj -> external_at (addr A) (LibraryMixed.destination r) = Some key ->
  BufferedOrigin.generic_ask w (program A) (addr A) (LibraryGeneric.only (env A) (site_name site) r key) c how site b xs m p u F thread d ->
  local_step p SelectIndirectLink.generic_line u (symbol_name b) (fun v => exists o t,
    SelectLibrary.library_delivery F (rebind w d) inner k v site o t /\ LinkedIR.accepted (ColdProduce.leaf extra) (env A) site xs m o t).
Definition Named := forall j q r l site b xs p u F thread d,
  let B := files j in let m := lc_mem l in let k := address_of (addr A) (S p) in let child := invoke b xs m u k in
  JointInvariant.cut (extra:=extra) raw V providers i D how c l site xs ->
  BufferedOrigin.generic_ask w (program A) (addr A) (table A) c how site b xs m p u F thread d ->
  getter_route files locate i j r (site_name site) -> defines_packet B site -> generic_route L A B site b q ->
  unique_line files locate i (S p) ->
  JointInvariant.offer (extra:=extra) raw locate units relocate V providers start first i D j q how c p SelectIndirectLink.generic_line u
    (fun t => SelectCrossProtect.slots_at (BufferedOrigin.lender c) t /\ exists o z,
      PacketRoot.packet_delivery (LinkedIR.E_link_roots extra L) (fun K => SelectFramedSafety.returned_slots (rebind w d) F child t K z)
        F (rebind w d) (env B) child k t o z /\ Joint.receipt (extra:=extra) raw V providers i D l site xs o z).
Definition Entries := forall log p u j q v rest,
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  explains_extended_roots (extra:=extra) files locate units relocate V L start first log rest i i D c how -> inv rest i i D c how p u ->
  forall l, nth_error (code (files i)) p = Some l -> JointInvariant.form raw V providers i D j q l u ->
  Push.generic (extra:=extra) files locate V L first inv i p u j q v rest D c how /\
  Push.missed (extra:=extra) files locate relocate V L first inv i p u j q v rest D c how.
End Rows.
End PrivateRoots.
