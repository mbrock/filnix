(** A direct call clears RSI. A call through a [[thunk]] instead puts
    the address of the function object there. Both calls register the
    same argument types and result with the library. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRuntime SelectImport SelectRep SelectFile
  SelectCrossEdge FunctionImage ImageViews SelectContext FileCuts NextChoice Located OpenLocated SelectDriver
  Amd64AuditDecode Amd64AuditTransfer SelectRouting SelectPacket SelectImportPacket.
From Backend Require BufferedOrigin LinkedIR CallerCut JointInvariant JointFamilies Joint DirectManifest BufferEntry SelectRun
  LibraryMixed LibraryChoice LibraryGeneric DeliveryDesign SelectFramedSafety SelectIndirectExit ImagePolicy ImageRedirect
  SelectOutsideForm SelectLibraryLocals SelectImportRoots SelectInv SelectLocalPrefix History.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma binding ge site r : let n := site_name site in let b := LibraryGeneric.binding_for ge n r (LibraryMixed.key n r) in
  LibraryMixed.params r = map arg_class (site_args site) -> LibraryMixed.result r = Abi.result_ret (site_result site) ->
  map fst (fn_params (callee b)) = map arg_class (site_args site) /\ fn_ret (callee b) = Abi.result_ret (site_result site) /\
  variadic_func (callee b) = false.
Proof.
  intros n b Params Ret. unfold b,LibraryGeneric.binding_for. cbn [callee fn_ret fn_params].
  split; [rewrite map_map,<- Params; apply map_id|]. split; [exact Ret|].
  unfold variadic_func. cbn [fn_ret fn_blocks]. rewrite Ret. now destruct (site_result site).
Qed.

Section Library.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Let provider := DirectManifest.owner providers.
Let files := NextChoice.image raw provider V.
Let L := NextChoice.links files provider.
Let E := LinkedIR.E_link L.
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Let A := files i.
Let w := active_world V i D.
Variable library : id -> LibraryOffer.manifest.
Variable site : call_site.
Let n := site_name site.
Let args := site_args site.
Variable r : LibraryMixed.spec.
Let dst := LibraryMixed.destination r.
Let key := LibraryMixed.key n r.
Let b := LibraryGeneric.binding_for (env A) n r key.

Lemma entry xs m k u F : let inner := invoke b xs m u k in let child := call_machine inner in
  let base := get_reg S64 RSI u in
  library i n = Some r -> Abi.call_signature (site_result site) args = Some (LibraryMixed.signature r) ->
  LibraryMixed.params r = map arg_class args -> LibraryMixed.result r = Abi.result_ret (site_result site) ->
  fast_object w n = Some (LibraryMixed.signature r,dst) -> external_at (addr A) dst = Some key ->
  SelectImport.entry_for (addr A) dst key ->
  (base = 0 \/ (function_lower w n = Some base /\ symbol_address (rt A) (function_object_symbol (name_text n)) = Some (base-16) /\
    accessible S64 base u = true /\ word_at u base = dst)) ->
  (find_fn (env A) n = None /\ external_target (env A) n = true /\ is_free_name n = false) ->
  continuation F = k -> limit child <= stack child + 2 * import_pop args + import_alloc args + 40 ->
  wire F = args_of (callee b) -> SelectFramedSafety.valid_context w F inner -> entered F w inner ->
  BufferedOrigin.fast w (program A) c BufferedOrigin.ordinary F inner ->
  DeliveryDesign.entry w (addr A) (env A) (LibraryChoice.named library i n) (program A) c BufferedOrigin.ordinary site b xs m k u F.
Proof.
  intros inner child base Spec Sig Params Ret Fast Ext Key RSI (Find & Global & Free) Cont Low Wire Valid Enter Source.
  destruct (binding (env A) site r Params Ret) as (Types & Result & Fixed).
  split.
  - exists r. split; [unfold LibraryChoice.named; fold n; now rewrite term_eqb_refl|].
    split; [unfold DeliveryDesign.tag_ok; fold args; now rewrite Sig,Z.eqb_refl|].
    split; [reflexivity|]. split; [unfold b,LibraryGeneric.binding_for; cbn [callee fn_params]; rewrite map_map; symmetry; apply map_id|].
    split; [reflexivity|]. exact (conj Fast (conj Ext (conj Key RSI))).
  - exact (conj Find (conj Global (conj Free (conj eq_refl (conj Fixed (conj Result (conj Types
      (conj Cont (conj Low (conj Wire (conj Valid (conj Enter Source)))))))))))).
Qed.
End Library.
