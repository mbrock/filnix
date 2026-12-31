(** A registration grants nothing until a selected call actually routes
    outside the image. The library answers only for that call's name.
    No top theorem uses this route yet. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Layout Amd64Flow Amd64ProcedureLoop Amd64File SelectCrossEdge FunctionImage
  ImageViews LibraryMixed SelectRuntime.
From Backend Require ImageLibrary DirectManifest SelectOutsideForm LibraryOffer SelectPacket SelectImport.
From Backend Require LibraryChoice ImageRedirect.
From Backend Require Import Redirect DeliveryDesign.
Import ListNotations.
Local Open Scope string_scope.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Image.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable i : id.
Let files := DirectManifest.image raw V providers.
Let A := files i.
Let w := at_file V i.
Definition grant D c how x := forall n sig d args,
  ImageRedirect.request x = Some (n,sig,d,args) ->
  Redirect.additional raw locate relocate V providers library i n sig d args = true ->
  per_entry (extra:=extra) (ImageViews.active_world V i D) (addr A) (env A) (LibraryChoice.named library i n) (program A) c how.

Lemma checked_redirect n sig d args : image_linked files locate units relocate ->
  additional raw locate relocate V providers library i n sig d args = true ->
  let target := SelectOutsideForm.target n sig in
  exists r, library i n = Some r /\ DirectManifest.owner providers n = None /\
    DirectManifest.lookup raw V providers (env A) n = None /\ table A n = None /\
    find_fn (env A) n = None /\ external_target (env A) n = true /\ is_free_name n = false /\
    signature r = sig /\ Abi.call_signature d args = Some sig /\ result r = Abi.result_ret d /\
    params r = map SelectPacket.arg_class args /\ fast_object w n = Some (sig,destination r) /\
    symbol_address (rt A) (getter_symbol (name_text n)) = Some (getter r) /\ locate (getter r) = None /\
    SelectImport.entry_for (addr A) (destination r) (key n r) /\
    bound_outside files locate units relocate i target (destination r) /\
    external_at (addr A) (destination r) = Some (key n r) /\
    outside_call files locate relocate i (ins0 "call" [sym target]) = Some (key n r) /\
    forall u, foreign files locate relocate i (ins0 "call" [sym target]) u = None.
Proof.
  intros Link. unfold additional. destruct (DirectManifest.owner providers n) eqn:Miss; [discriminate|].
  destruct (library i n) as [r|] eqn:Named; [|discriminate].
  destruct (Abi.call_signature d args) as [tag|] eqn:Call; [|discriminate].
  rewrite !andb_true_iff,!Z.eqb_eq. intros [[[[[Tag Eq] Types] Exact] Outside] Here]. subst tag.
  pose proof (actual files locate units relocate i _ _ _ Link Here) as Route.
  destruct (ImageLibrary.routes files locate i w n sig units Outside) as
    ((dst & Fast & Out) & (g & Get & Gone) & No & Absent).
  unfold exact_entry in Exact. fold files A w in Exact. fold A in Get. rewrite Fast,Get in Exact.
  destruct (find_fn (env A) n) eqn:Find; [discriminate|].
  destruct (line_at _ _) eqn:Line; [discriminate|].
  destruct (external_at _ _) as [k|] eqn:Key; [|discriminate].
  destruct (reporter_reason _) eqn:Report; [discriminate|].
  rewrite !andb_true_iff,!negb_true_iff,!Z.eqb_eq,String.eqb_eq,String.eqb_neq in Exact.
  destruct Exact as [[[[[[Ext Free] _] Dst] Getter] Name] Fail]. subst dst g k.
  unfold abi in Types. apply andb_true_iff in Types as [Ret Args].
  destruct (DirectManifest.ret_dec _ _) in Ret; [|discriminate].
  destruct (list_eq_dec _ _ _) in Args; [|discriminate].
  assert (Empty : DirectManifest.binding_at raw V providers n = None).
  { unfold DirectManifest.binding_at. now rewrite Miss. }
  assert (Lookup : DirectManifest.lookup raw V providers (env A) n = None)
    by (unfold DirectManifest.lookup; now rewrite Find,Empty).
  assert (Row : table A n = None).
  { change (DirectManifest.imports_at raw V providers i n = None). unfold DirectManifest.imports_at.
    change (find_fn (env (raw i)) n = None) in Find. now rewrite Find,Empty. }
  assert (Entry : SelectImport.entry_for (addr A) (destination r) (key n r)).
  { split; [exact Line|]. exists (key n r). repeat split; assumption. }
  destruct Route as (Bound & _ & OutsideCall & Missed).
  exists r. repeat (first [assumption | split | symmetry; assumption]).
Qed.
End Image.
End PrivateRoots.
