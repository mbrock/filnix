(** A function pointer can select a function in the caller's own file.
    Both signature checks must preserve the caller's history, even when
    execution stops at the public entry before the shim loads arguments. *)

From Backend Require ColdRequest PointerMode Rows.
From Stdlib Require Import String List ZArith Bool Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Semantics.
From Backend Require Import Asm Amd64Flow SelectTerms Plan Regs Amd64File Amd64Labels Amd64AuditCompiler Located SelectRep
  SelectCall SelectDriver SelectRuntime SelectInv SelectImportLane SelectRouting SelectCrossEdge
  FunctionImage ImageViews SelectReturn SelectTrack SelectLayout SelectFamilies.
From Backend Require BufferedOrigin Lift DirectManifest NextChoice JointFamilies JointInvariant
  Amd64Compiled SelectDynamicForm.
From Backend Require SendCut PointerLocal.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Run.
Context {extra : list Values.ptr}.
Context {loader : option ColdRequest.snapshot}.
Context {count:nat} {arms:JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Context (raw:id -> file) (locate:Z -> option (id * nat)) (units:id -> nat) (relocate:id -> string -> option Z)
  (V : @views count) (providers:list (name * id)) (root:id) (first:function_call).
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Variable evidence : @SendCut.evidence count.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Variable i : id.
Variable D : footprint.
Let w := active_world V i D.
Let ptr := JointFamilies.ptr arms.
Let pol := policy_of (PointerMode.mode (loader:=loader) (extra:=extra) raw V providers ptr locate units relocate root first evidence Linked Services i D BufferedOrigin.ordinary).
Let A := files i.
Let ge := env A.
Let md := program A.
Let lo := layout_of md.
Let E := Rows.effect loader extra L.

(** The signature comparison chooses which call sequence runs. Only a
    pointer call can leave a result pending or stop at the shim. *)
Definition residual (hit:bool) := forall (result:FileCall.exit_contract), SelectCall.local_exit result -> forall os (a:addresses (rt A) (output_lines os)) (route:routing a)
    c x ord eb off op idx d p sig args size cells need results st locals cs pt m fuel parent u,
  let before := mkLConfig (mkLFrame (fn x) st locals None pt) cs m fuel in
  let pc := start os x in
  A = File md (output_lines os) (rt A) a ge (table A) -> policy_of route = pol ->
  JointInvariant.entry_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first i D c BufferedOrigin.ordinary ->
  (local_objects (fn x) <> [] -> 2^47 <= fst (local_space w) /\ stable w) ->
  Amd64Compiled.force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> listing os (index x) (fn x) (lowered x) (context x) ->
  SelectDriver.action x = Instruction ord eb off op -> instruction_at x ord eb off op pt ->
  SelectDynamicForm.decode op = Some (idx,d,p,sig,args,size,cells,need,results) -> ptr i os x = true ->
  tracking E md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_by w md os a ge true route)) c before pc u ->
  frame_ready before -> active_frame w md os a c parent before u -> SelectRouting.reaches route c pc u ->
  forall n lw g, pair_input (context x) parent u (Tmp p) lw lw ->
    Term.lookup p (view (lo_place lo (fn x)) st) = Some (WPtr (mkPtr lw (Fn n))) ->
    function_lower w n = Some lw -> function_pointer ge n = Some (mkPtr lw (Fn n)) ->
    DirectManifest.owner providers n = Some i -> find_fn ge n = Some (Semantics.Defined g) ->
    find_direct n md = Some (Semantics.Defined g) ->
    SelectDynamicForm.path_facts md sig args (Abi.result_ret (binding_of (context x) d)) n g ->
    fam_dynamic_for true md x = true -> PointerLocal.entries raw V providers i n lw g sig D ->
    PointerLocal.private raw V providers i n g args ->
    (match Abi.public_object g with
     | Some (FastAndGeneric tag _ _ _) => Z.eqb tag sig
     | _ => false end) = hit ->
          run_by route (OutsideStep:=E) FileCall.owned result ge lo (cuts os md)
            (rep os md (fun d last h v =>
              tracking E md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_by w md os a ge true route)) d last h v \/
              ptr i os x = true /\ ((exists dest,
                tracking E md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_at_by w md os a ge true route [dest])) d last h v) \/
                tracking E md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (SelectFamilies.bridge w md os a ge true (services route w md))) d last h v))) c false before pc u.
End Run.
