(** The same machine call can suggest several destinations. These
    obligations distinguish local helper steps from calls that suspend
    the caller and rule out destinations the checker rejects.
    This file states the obligations and proves none of them. *)
From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File
  Gimso SelectTerms SelectRep SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews.
From Backend Require Joint DirectManifest NextChoice BufferedOrigin DirectGrants ImagePolicy LibraryChoice
  LibraryOffer LibraryMixed SelectOutsideForm DeliveryDesign ImageRedirect SelectFree SelectIndirectLink
  GenericMiss Push ImageExtended.
Import ListNotations.
Local Open Scope string_scope.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Rows.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable units : id -> nat.
Variable V : @views count.
Variable providers : list (name * id).
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable library : id -> LibraryOffer.manifest.
Variable below : id -> bool.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Variable how : BufferedOrigin.binding.
Let A := files i.
Let w := active_world V i D.
Let route := Joint.choose_route raw units V providers locate relocate library below i.
Let grant := Joint.grant_roots (extra:=extra) raw units V providers locate relocate library below i D c how.
Definition RedirectStep := forall x n sig d args,
  route x = Joint.redirect -> grant x -> ImageRedirect.request x = Some (n,sig,d,args) ->
  image_linked files locate units relocate ->
  exists r, library i n = Some r /\ LibraryMixed.signature r = sig /\ table A n = None /\ L (env A) n = None /\
    bound_outside files locate units relocate i (SelectOutsideForm.target n sig) (LibraryMixed.destination r) /\
    forall p u site b xs m F thread childD, site_name site = n ->
    let k := address_of (addr A) (S p) in let child := invoke b xs m u k in
    DeliveryDesign.entry w (addr A) (env A) (LibraryChoice.named library i n) (program A) c how site b xs m k u F ->
    registered_at w thread child F childD ->
    nth_error (code A) p = Some (ins0 "call" [sym (SelectOutsideForm.target n sig)]) ->
    (S p < List.length (code A))%nat -> get_reg S64 RSI u = 0%Z ->
    DeliveryDesign.local_answer files locate relocate i p (ins0 "call" [sym (SelectOutsideForm.target n sig)]) u
      (DeliveryDesign.receive (extra:=extra) w (env A) site xs m F childD child k).
Definition FreeStep := forall x, route x = Joint.release -> grant x ->
  free_at files locate units relocate i /\ SelectFree.free_links w (addr A) (program A) (env A).
Definition Helpers := DirectGrants.guarded_grants files V first locate relocate ->
  DirectGrants.frame first (call_machine c) -> In (IFunc (call_function c)) (program A) ->
  (BufferedOrigin.buffered c = true -> Joint.loans raw V providers locate relocate i D c) ->
  ImagePolicy.selected_sites files locate relocate w i (BufferedOrigin.lender c).
Definition form p u j q l := (exists s, l = ins0 "call" [sym s]) \/ (exists s, l = ins0 "call" [plt s]) \/
  (l = SelectIndirectLink.generic_line /\
   ((exists n b, table A n = Some b /\ function_lower w n = Some (get_reg S64 RSI u) /\
     fast_object w n = None /\ symbol_name b = impl_symbol 0 (name_text n) /\
     label_pc (code (files j)) (symbol_name b) = Some q) \/
    exists E a from d child bound reply, GenericMiss.miss_roots files locate relocate V L extra i p u j q E a from d child bound reply)).
Variable invariant : list (@suspended count * BufferedOrigin.binding) -> id -> id -> footprint -> function_call -> BufferedOrigin.binding -> nat -> machine -> Prop.
Definition Exclude := forall p u j q v rest l, built (files j) -> nth_error (code A) p = Some l -> form p u j q l ->
  Push.thunk (extra:=extra) files V L first invariant i p u j q v rest D c how /\
  Push.fast (extra:=extra) files locate relocate V L first invariant i p u j q v rest D c how /\
  Push.refused (extra:=extra) files locate relocate V L invariant i p u j q v rest D c how.
End Rows.
End PrivateRoots.
