(** A named call can change memory before the first service call. The
    caller uses the payment for that change to recover its reservation.
    The processor then installs the result without advancing the IR. *)
From Stdlib Require Import List ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64File Amd64AuditCompiler
  Amd64Compiled Amd64StaticUsesLines Amd64ProcedureLoop Located LocatedAllocation Gimso SelectTerms SelectRep
  SelectStack SelectCall SelectDriver SelectInv SelectRetained SelectProjection SelectResult SelectRouting
  SelectImportRoots SelectImportResult SelectImportLane SelectRelease ServiceCallerCuts.
From Backend Require SelectRuntime SelectFramed SelectReserved History OpenLocated ServiceInstall.
Import ListNotations.
Local Open Scope Z_scope.

Theorem resume_install extra L w md os {rt} (a : addresses rt (output_lines os)) ge (route : routing a)
    c l at_pc before call xs o m v entry parent pl rc ls K ro arrays dest k pc pop effect result :
  let lo := layout_of md in let E := LinkedIR.E_link_roots extra L in
  let base := call_machine c in let lf := lc_frame l in let f := lf_fn lf in let pm := lo_place lo f in
  let fresh := mkLConfig (with_store lf (refresh (lf_store lf) v)) (lc_callers l) (lc_mem l) (lc_fuel l) in
  let caller := cut extra L w md os a ge route [] in
  caller c l at_pc before ->
  SelectReserved.local_rows w (lc_mem l) (lf_locals lf ++ flat_map (fun p => lf_locals (fst p)) (lc_callers l)) ->
  (forall st, let next := resume_at l call m st in
    SelectLocalState.live w md c next v /\ local_roots w md c next v K ro) -> OpenIR.open_site ge (config_of lo l) call ->
  map_option (arg_x ge (view pm (lf_store lf))) (site_args call) = Some xs ->
  LinkedIR.accepted E ge call xs (lc_mem l) o m -> History.paid w (lc_mem l) m ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> dynamic_home pm rc dest -> site_result call = binding_of rc dest ->
  0 <= pop <= stack_slack - 16 -> (forall h, active_frame w md os a c parent fresh (released pop h v)) ->
  backed c v -> chain md base (lc_callers l) parent v ls -> waiting_all w md K m ro v (lc_callers l) ls ->
  SelectRuntime.typed (projection md (waiting_calls l call) (frame_link rc parent :: ls) base entry) w K m ro v ->
  SelectFramed.retained_world w md c m v K ro arrays -> SelectMap.mapped_slots w base K m v ->
  SelectRuntime.lock_state w (bytes v) (tls base) = SelectRuntime.released ->
  SelectRuntime.origin_links w rt -> caller_registers m v K ro (type_of rc dest) k o ->
  (forall p, o = Ret (WPtr p) -> SelectRuntime.home_lower w K m ro v (get_reg S64 RCX v) (ptr_cap p)) ->
  resume_suffix md os pc -> (forall st, let next := resume_at l call m st in
    channel_window md os (lc_frame next) (lc_callers l) rc (channels_of dest) pop pc /\ exists x, site os md x next pc) ->
  force_pieces (module_code_allocated md) = Some os ->
  exists next, lc_mem next = m /\ OpenLocated.open_lstep E ge lo l next /\
    run_by route (OutsideStep:=effect) FileCall.owned result ge lo (cuts os md) (rep os md caller) c false next pc v.
Proof.
  intros lo E base lf f pm fresh caller [Past [Ready Outside Origin Reach Replay _ Phase _ Program _ Bank]] Rows
    Objects Site Args Safe Paid Plan Ctx Framed Home Res Room States Back Chain Size Saved Heap Scan Lock Origins
    Regs Root Suffix Window Built.
  assert (Control : frame_ready l).
  { destruct (OpenIR.site_instruction _ _ _ Site) as [_ (i & At & _)].
    change (phase w md os a c l at_pc before) in Phase.
    destruct Phase as [inner fr st cs fuel j u Fr _ _ _ _|l j u Frame _ _|l j u rc' d _ [Frame _] _|]; try assumption.
    - unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
      injection Fr as <-. cbn [config_of c_frame lc_frame placed fr_at lf_at] in At. destruct (variadic_func _); discriminate.
    - discriminate. }
  destruct (ServiceCallerCuts.resume extra L w md os a ge route c l call xs o m v entry parent pl rc ls K ro arrays
    dest k pc pop Past (proj2 Paid c _ Rows Bank) Program Ready Reach Replay Outside Origin Control Objects Site Args
    Safe Paid Plan Ctx Framed Home Res Room States Back Chain Size Saved Heap Scan Lock Origins Regs Root Suffix Window Built)
    as (next & Memory & Step & Interior & _ & Pending).
  exists next. split; [exact Memory|]. split; [exact Step|].
  exact (ServiceInstall.finish (history extra L w md ge) w md os a ge route _ c next pc v effect result Origins Interior Pending).
Qed.
