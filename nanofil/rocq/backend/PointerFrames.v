(** A program can call a library function through a pointer. The library
    may then enter at a fast service or at an adapter, and the caller's
    tag comparison decides which. Startup reads tables that the loader
    relocated, so a later proof needs every successful call to preserve
    the atomic slots that describe them. The ordinary library contract
    allows a call to change a slot without changing a byte, so the
    runtime owes this fact separately. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Values Semantics ExternalMachine.
From Backend Require Import Amd64Compiled SelectImportLane Regs SelectTerms SelectDriver SelectRuntime SelectCrossEdge
  FunctionImage ImageViews.
From Backend Require BufferedOrigin ColdRequest ColdOutsideInvoke DirectManifest JointFamilies JointInvariant
  NextChoice OpenIR OutsideChoice OutsideDispatch OutsideEvidence OutsideRow OutsideService PointerCut SelectDynamicForm.

Section Image.
Context {count:nat} {extra:list ptr} {arms:JointFamilies.tests count} {loader:option ColdRequest.snapshot}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable root : id.
Variable first : function_call.
Variable shared : Z -> option string.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let abort := JointFamilies.abort arms.

(** The promise concerns one call. An equal tag selects the fast entry,
    and only the address that startup checked can make that call. A
    different tag selects the adapter for the arguments in the plan. In
    both cases the ordinary library contract already holds, and the
    runtime adds the atomic slots to a successful reply. *)
Definition answer i D c how os x tag l call xs := let w := active_world V i D in let n := site_name call in
  forall base, function_lower w n = Some base ->
  (tag = OutsideRow.object_tag (at_file V i) n -> forall pc g entry key,
    OutsideDispatch.checked_pc (raw i) os x = Some pc ->
    OutsideEvidence.row (extra:=extra) raw locate V providers abort shared i pc n base tag (site_result call) (site_args call) ->
    OutsideChoice.selected owner files locate i w shared call tag g entry key ->
    forall v, OutsideService.framed (extra:=extra) files locate i w shared how c l call xs g tag entry key pc v) /\
  (tag <> OutsideRow.object_tag (at_file V i) n -> forall g generic key,
    OutsideRow.row (OpenIR.E_roots extra) files locate i w abort n base g generic key OutsideRow.Adapter
      (OutsideRow.object_tag w n) (site_result call) (site_args call) ->
    ColdOutsideInvoke.success (extra:=extra) files i w n base g generic key (site_result call) (site_args call)).

(** The runtime owes a reply only for a call that the linked program
    makes. The program has entered the caller. The caller's own plan
    contains the instruction, the plan allows a call through a pointer
    there, and the caller has reached a call that has the operands of
    this instruction. No file of the image defines the target. Without a loader snapshot
    no table needs protection, so the runtime owes nothing. *)
Definition replies := match loader with
  | None => True
  | Some _ => forall i D c how,
    JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers root first i D c how ->
    how = BufferedOrigin.ordinary \/ BufferedOrigin.buffered c = true ->
    forall os x, force_pieces (module_code_allocated (program (files i))) = Some os ->
    In x (items (program (files i))) -> JointFamilies.ptr arms i os x = true ->
    forall ord eb off op idx d p tag args size cells need results,
    SelectDriver.action x = Instruction ord eb off op ->
    SelectDynamicForm.decode op = Some (idx,d,p,tag,args,size,cells,need,results) ->
    forall l call xs, site_result call = binding_of (context x) d -> site_args call = args ->
    PointerCut.cut (extra:=extra) raw V providers i D how c l call xs -> owner (site_name call) = None ->
    answer i D c how os x tag l call xs
  end.
End Image.
