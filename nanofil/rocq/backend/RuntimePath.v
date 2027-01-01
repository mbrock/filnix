(** When no file owns a name, the caller can use a library [[thunk]]
    or the generic entry. We recover the library contract for the
    path that the image check selected. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Flow Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews SelectCrossEntry.
From Backend Require Resolution DirectManifest NextChoice PacketManifest SelectPacket ImageRedirect PacketChoice DirectCheck LibraryChoice LibraryOffer SelectOutsideForm.
Import ListNotations.
Local Open Scope string_scope.
From Backend Require Joint BufferedOrigin BufferedEvent LibraryMixed LibrarySegment ColdReply ColdReplyFixed LibraryGeneric ColdProduce LinkedIR SelectLibrary.
From Backend Require FixedPolicy LibraryOffer DeliveryProof ColdRequest.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Variable loader : option ColdRequest.snapshot.
Section Static.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable L : LinkedIR.links.
Variable i : id.
Variable D : SelectRuntime.footprint.
Variable c : function_call.
Let A := files i.
Let w := ImageViews.active_world V i D.
Let md := program A.
Let ge := env A.
Definition buffer_path n r args dst :=
  exists lib b obj, SelectLibrary.library_imports w md (addr A) ge lib (FixedPolicy.leaf loader extra) c /\
    lib n = Some b /\ find_fn ge n = None /\ external_target ge n = true /\ is_free_name n = false /\
    fn_ret (SelectImport.callee b) = Abi.result_ret r /\ SelectRuntime.fast_object w n = None /\
    SelectRuntime.function_lower w n = Some obj /\ SelectImport.generic_header w obj dst /\
    SelectImport.entry_for (addr A) dst (SelectImport.symbol_name b) /\ SelectLibrary.generic_capable r args = true.
(** The runtime must answer for this specific function. The linker
    must leave the call at its local thunk and place both the getter
    and the implementation outside the compiled image. *)
Definition library_path n sig r args := let target := SelectOutsideForm.target n sig in
  exists dst g, L ge n = None /\
    locate dst = None /\ symbol_address (rt A) (getter_symbol (name_text n)) = Some g /\ locate g = None /\
    (forall k q, ~ overrides files units i target k q) /\
    (forall z, ~ bound_outside files locate units relocate i target z) /\
    ((exists lib, (forall label rest jump, LibraryOffer.contract_at (FixedPolicy.leaf loader extra) w (addr A) ge lib md c (mkCallSite label r n args rest jump)) /\
      forall label rest jump, LibrarySegment.row w (addr A) ge lib (mkCallSite label r n args rest jump) sig dst) \/
     buffer_path n r args dst).
End Static. Section Runtime. Context {count:nat}. Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Variable marks : id -> bool.
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Let A := files i.
Let choose := Joint.choose_route raw units V providers locate relocate library marks i.
Let grant := Joint.grant_roots (extra:=extra) raw units V providers locate relocate library marks i D c BufferedOrigin.ordinary.
Let path := library_path files locate units relocate V L i D c.
Lemma local_path x n sig d args : ready (active_world V i D) (program A) c ->
  ImageRedirect.request x = Some (n,sig,d,args) -> owner n = None ->
  PacketChoice.route raw locate units relocate V providers library i x = true -> grant x ->
  ((choose x = Joint.thunk /\ LibraryMixed.runtime raw V providers locate relocate library i n sig d args = true) \/
   (choose x = Joint.generic /\ LibraryMixed.runtime raw V providers locate relocate library i n sig d args = false)) ->
  (choose x = Joint.thunk -> FixedPolicy.keep loader = true -> ColdReply.reply (extra:=extra) raw locate units relocate V providers library marks i D c BufferedOrigin.ordinary Joint.thunk x) ->
  path n sig d args.
Proof.
  intros Ready Req Own Test Grant Branch Reply. pose proof Grant as Original.
  assert (Miss : L (env A) n = None) by (unfold L,NextChoice.links; rewrite Own; now destruct (find_fn _ _)).
  unfold grant,Joint.grant_roots in Grant. fold choose in Grant.
  destruct Branch as [[Way Fast]|[Way Slow]]; rewrite Way,Req in Grant.
  - destruct (LibraryMixed.checked_runtime raw units V providers locate relocate library i n sig d args Own Fast) as [r Bound].
    pose proof Bound as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gone & Symbol & Outside & _ & _ & _ & NoOverride & NoBound & _).
    exists (LibraryMixed.destination r),(LibraryMixed.getter r). do 6 (split; [assumption|]).
    left. exists (LibraryChoice.named library i n). split.
    { intros label rest jump. destruct loader.
      - exact (ColdReplyFixed.thunk (extra:=extra) raw locate units relocate V providers library marks i D c x (mkCallSite label d n args rest jump) sig (Reply Way eq_refl) Way Original Req).
      - exact (DeliveryProof.thunk_corollary (extra:=extra) _ _ _ _ _ _ _ _ Grant (mkCallSite label d n args rest jump)). }
    intros label rest jump. set (site := mkCallSite label d n args rest jump).
    destruct (LibrarySegment.checked raw units V providers locate relocate library i D site sig r Bound) as (_ & _ & Row).
    unfold LibrarySegment.row,LibraryChoice.named. cbn [site_name]. rewrite term_eqb_refl. exact Row.
  - pose proof (BufferedEvent.fixed _ _ _ Ready) as Fixed. rewrite Fixed in Grant.
    assert (Old : LibraryGeneric.grant_by (FixedPolicy.leaf loader extra) raw V providers library i D c n).
    { intros r obj key Spec Pin Ext. destruct (Grant r obj key Spec Pin Ext) as [Header Law].
      split; [exact Header|]. intros site b xs m p u F thread delta Ask.
      apply (proj2 (BufferedOrigin.generic_ask_fixed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fixed)) in Ask.
      specialize (Law _ _ _ _ _ _ _ _ _ Ask). destruct loader; [exact Law|].
      unfold SelectLibrary.library_answer in Law |- *. cbv zeta in Law |- *.
      destruct (call_helper _ _ _); [|exact Law]. destruct Law as (o & t & Delivered & [Safe _] & Bound).
      exists o,t. exact (conj Delivered (conj Safe Bound)). }
    unfold PacketChoice.route in Test. fold owner in Test.
    pose proof (PacketChoice.numeric x) as Num. rewrite Req in Num.
    destruct (PacketChoice.packet_request x) as [[[[name [s|]] res] ys]|]; try discriminate.
    injection Num as <- <- <- <-. rewrite Own in Test.
    unfold LibraryChoice.check in Test. fold owner in Test. rewrite Req,Own,Slow in Test.
    destruct (LibraryGeneric.checked_by (FixedPolicy.leaf loader extra) raw locate relocate V providers library i units D c n sig d args Test Old)
      as (lib & b & obj & dst & g & Law & _ & Row & Find & Ext & Free & Ret & Object & Pin & Header & Entry & Cap & Gone & Symbol & Outside & NoOverride & NoBound).
    exists dst,g. do 6 (split; [assumption|]). right. exists lib,b,obj. repeat (first [assumption | split]).
Qed.
End Runtime.
End PrivateRoots.
