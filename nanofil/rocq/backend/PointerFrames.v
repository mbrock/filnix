(** A program can call a library function through a pointer. The library
    may then enter at a fast service or at an adapter, and the caller's
    tag comparison decides which. Startup reads tables that the loader
    relocated, so a later proof needs every successful call to preserve
    the atomic slots that describe them. The ordinary library contract
    allows a call to change a slot without changing a byte, so the
    runtime owes a stronger reply at these calls. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Values Semantics ExternalMachine.
From Backend Require Import Amd64Compiled SelectImportLane Regs SelectTerms SelectDriver SelectRuntime SelectCrossEdge
  FunctionImage ImageViews.
From Backend Require BufferedOrigin ColdRequest ColdOutsideInvoke DirectManifest JointFamilies JointInvariant
  NextChoice OpenIR OutsideChoice OutsideDispatch OutsideRow OutsideService PointerCut SelectDynamicForm.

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

(** The runtime owes a reply only for a call that the linked program
    makes. The program has entered the caller. The caller's own plan
    contains the instruction, the plan allows a call through a pointer
    there, and the caller has reached a call that has the operands of
    this instruction. No file of the image defines the target. *)
Definition reached i D c how os x tag l call xs base :=
  JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers root first i D c how /\
  (how = BufferedOrigin.ordinary \/ BufferedOrigin.buffered c = true) /\
  force_pieces (module_code_allocated (program (files i))) = Some os /\
  In x (items (program (files i))) /\ JointFamilies.ptr arms i os x = true /\
  (exists ord eb off op idx d p size cells need results,
    SelectDriver.action x = Instruction ord eb off op /\
    SelectDynamicForm.decode op = Some (idx,d,p,tag,site_args call,size,cells,need,results) /\
    site_result call = binding_of (context x) d) /\
  PointerCut.cut (extra:=extra) raw V providers i D how c l call xs /\
  owner (site_name call) = None /\ function_lower (active_world V i D) (site_name call) = Some base.

(** Startup has checked the entry that the call selects. An equal tag
    selects a fast service at the checked address, and a different tag
    selects the adapter of a declared function. The runtime answers that
    one call, and a successful reply both meets the library contract and
    keeps the atomic slots. The row of the adapter also names its entry
    and covers a refusal or a call to free. *)
Definition answer i D c how os x tag l call xs base := let w := active_world V i D in let n := site_name call in
  (forall pc g entry key, OutsideDispatch.checked_pc (raw i) os x = Some pc ->
    OutsideChoice.selected owner files locate i w shared call tag g entry key ->
    forall v, OutsideService.framed (extra:=extra) files locate i w shared how c l call xs g tag entry key pc v) /\
  (tag <> OutsideRow.object_tag (at_file V i) n -> forall g, OutsideRow.lookup (at_file V i) n = Some g ->
    exists generic key, OutsideRow.row (OpenIR.E_roots extra) files locate i w abort n base g generic key OutsideRow.Adapter
      (OutsideRow.object_tag w n) (site_result call) (site_args call) /\
    ColdOutsideInvoke.success (extra:=extra) files i w n base g generic key (site_result call) (site_args call)).

(** Without a loader snapshot no table needs protection. The caller then
    uses the library contract that startup receives for each site. *)
Definition replies := match loader with
  | None => True
  | Some _ => forall i D c how os x tag l call xs base,
    reached i D c how os x tag l call xs base -> answer i D c how os x tag l call xs base
  end.
End Image.
