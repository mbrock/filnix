(** After a function check succeeds, the caller must find the code that
    the pointer names. The target can belong to this file, to another
    compiled file or to a library. Each case must respect the same
    stack space that the caller borrowed for its argument packet. *)
From Backend Require PacketShim SendCut PushPlan.
From Backend Require Import Emit SelectPacket SelectFastSetup.
From Backend Require ColdRequest PointerMode Rows.
From Stdlib Require Import String List ZArith Bool Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Steps.
From Backend Require Import Asm Amd64Flow SelectTerms Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64ProcedureLoop
  Amd64File Amd64AuditCompiler Amd64StaticUsesLines Located LocatedAllocation SelectRep SelectStack
  SelectCall SelectRuntime SelectInv SelectRetained SelectInvoke SelectMoves SelectFragment
  SelectAdapterFrame SelectImport SelectImportLane SelectRouting SelectCrossEdge FunctionImage ImageViews
  Text SelectAuxSlot SelectTrack SelectLayout SelectCopy SelectLiveness SelectFamilies LocatedTyped
  EmitInst SelectDirect Amd64AuditInterface Amd64AuditWorld Amd64Survives SelectEntry SelectInstall
  SelectHomes SelectWire SelectReservation SelectWindows SelectDriver.
From Backend Require SelectSuspended SelectMixed BufferedOrigin Lift ExitHistory DirectManifest
  NextChoice JointFamilies JointInvariant LibraryOffer SelectDynamicForm SelectGenericSetup
  SelectFastWindow SelectFastForm SelectReservation.
From Backend Require BufferedBase BufferedInvoke BufferEntry Sites Inventory ImageWords ImageEnvironment Indirect.
From Backend Require Import Amd64Compiled Amd64Labels SelectReturn SelectFile SelectDriver.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Inductive target_kind := same | cross | outside.
Section Run.
Context {extra : list Values.ptr}.
Context {count:nat} {arms:JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Context (raw:id -> file) (locate:Z -> option (id * nat)) (units:id -> nat) (relocate:id -> string -> option Z)
  (V : @views count) (providers:list (name * id)) (library:id -> LibraryOffer.manifest) (provide:id -> name -> bool)
  (marks:id -> bool) (root:id) (first:function_call).
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Hypothesis Gates : JointFamilies.BeforeRows (extra:=extra) arms raw locate units relocate V providers library provide marks root first.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Variable i : id.
Variable D : footprint.
Let w := active_world V i D.
Let ptr := JointFamilies.ptr arms.
Let pol (loader : option ColdRequest.snapshot) evidence how := policy_of (PointerMode.mode (loader:=loader) (extra:=extra) raw V providers ptr locate units relocate root first evidence Linked Services i D how).
Let A := files i.
Let ge := env A.
Let md := program A.
Let lo := layout_of md.

(** The pointer must name the function at its exact address. The owner
    table then determines which entry rule the caller needs. *)
Definition classified kind T addr lw cap :=
  exists n, cap = Fn n /\ addr = lw /\ In n (map ImageEnvironment.key (ImageEnvironment.functions T)) /\
    function_lower w n = Some lw /\ function_pointer ge n = Some (mkPtr lw (Fn n)) /\
    function_check_res ge (mkPtr addr cap) = Some ok /\
    match kind with
    | same => DirectManifest.owner providers n = Some i /\ exists f, find_fn ge n = Some (Semantics.Defined f)
    | cross => exists j f, i <> j /\ DirectManifest.owner providers n = Some j /\ find_fn ge n = None /\ L ge n = Some (env (files j),f)
    | outside => Inventory.outside T n lw /\ DirectManifest.owner providers n = None /\ find_fn ge n = None /\ L ge n = None
    end.

(** The public call owns the packet, but the function body uses a private
    frame. The proof must keep both while the machine loads the pointer
    and chooses an entry point. *)
Section History.
Context {loader : option ColdRequest.snapshot}.
Let E := Rows.effect loader extra L.
Definition instruction_with evidence
    (checked : ImageEnvironment.table -> list (list (list line)) -> plan_item -> Prop)
    (grant : ImageEnvironment.table -> list (list (list line)) -> plan_item -> Z -> Values.cap -> Prop)
    (loaded : ImageEnvironment.table -> list (list (list line)) -> plan_item -> Prop)
    kind := forall c how os (a:addresses (rt A) (output_lines os)) (route:routing a)
    x ord eb off op idx d p sig args size cells need results st locals cs pt m fuel inner s u T addr lw cap K ro arrays next,
  let before := mkLConfig (mkLFrame (fn x) st locals None pt) cs m fuel in
  let pc := start os x in
  A = File md (output_lines os) (rt A) a ge (table A) -> policy_of route = pol loader evidence how ->
  JointInvariant.entry_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first i D c how ->
  BufferedOrigin.buffered c = true -> force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> listing os (index x) (fn x) (lowered x) (context x) ->
  action x = Instruction ord eb off op -> instruction_at x ord eb off op pt ->
  SelectDynamicForm.decode op = Some (idx,d,p,sig,args,size,cells,need,results) -> ptr i os x = true ->
  checked T os x -> grant T os x sig cap ->
  Indirect.registry raw V providers T ->
  (forall n, function_lower (shared_world V) n = ImageEnvironment.lower T n) ->
  loaded T os x -> fam_dynamic_for true md x = true ->
  BufferedInvoke.indexed (how:=how) w md os a ge inner E route c before pc u ->
  frame_ready before -> active_frame w md os a inner s before u -> SelectRouting.reaches route c pc u ->
  cuts os md pc = true -> BufferedBase.setup w md c inner ->
  limit (call_machine c) <= stack u <= stack (call_machine inner) ->
  pair_input (context x) s u (Tmp p) addr lw ->
  Term.lookup p (view (lo_place lo (fn x)) st) = Some (WPtr (mkPtr addr cap)) ->
  local_path ge lo [] before next -> lc_mem next = m -> guard_operand lo next lw cap ->
  retained_on w md c next u K ro arrays -> home_lower w K m ro u lw cap -> classified kind T addr lw cap ->
  (function_check_res ge (mkPtr addr cap) = Some (RTrap NotAFunction) -> lfinal ge lo next (Semantics.Trap NotAFunction)) ->
  fragment_with BufferEntry.owned (BufferedBase.checked E w ge) a c ge lo
    (fun dest l' t => dest = (@None target) /\ l' = next /\ t = set_reg S64 RCX lw (set_reg S64 RAX addr u))
    (rflight_load (context x) (Tmp p)) pc before u ->
  run_by route (OutsideStep:=E) BufferEntry.owned (BufferedBase.checked E w ge) ge lo (cuts os md)
    (let ordinary := BufferedBase.either w md os a how E ge route c in
     match kind with
     | same => PacketShim.post os md c (BufferedBase.state w md os a how E ge route c []) (ptr i os x = true) ordinary
     | cross | outside => ordinary end) c false before pc u.

End History.
Definition instruction_by := @instruction_with None.
Definition instruction := instruction_by (PushPlan.actual (extra:=extra) raw V providers)
  (fun T os x => Sites.full raw V providers locate marks T i os x = true)
  (fun T _ x _ _ => Indirect.outside (extra:=extra) raw locate V providers T (JointFamilies.abort arms) i x)
  (fun T _ _ => ImageWords.targets raw locate V providers marks T ptr).
End Run.
