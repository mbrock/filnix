(** The callee and the caller must agree on which return took place.
    The callee supplies one memory after releasing its local objects.
    We use that memory both to recover the saved [[root]] words and
    to advance the caller's IR. *)

From Stdlib Require Import List ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance Single ExternalMachine.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64File Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation
  Gimso SelectRep SelectFile SelectFragment SelectStack SelectCall SelectDriver SelectInv SelectMoves SelectResult
  SelectRetained SelectProjection SelectInvoke OpenIR OpenLocated OpenReplay SelectImportRoots SelectThunkExit
  SelectImportFrame SelectImport SelectImportEntry SelectImportResume SelectImportResult SelectReservation SelectRelease SelectImportPacket SelectImportLane.
From Backend Require SelectRuntime SelectFramed SelectContext SelectFramedSafety SelectRebind SelectMapChain SelectMapOuter SelectMapLocal SelectStubRoots SelectAuxDelivery.
From Backend Require SelectLocalState SelectLocalPrefix SelectLibraryRoom SelectLibraryLocals InitialCaps SelectBank.
Import ListNotations.
Local Open Scope Z_scope.

From Backend Require History LibraryReceipt.

(** No active or suspended frame has local objects here. The compiled
    callee's history therefore pays for the caller's entire reservation
    without a library contract for the call. *)
Theorem resume_delivery {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge c l site b xs o m u entry parent before
    pl rc ls K ro arrays dest k pc v y (loan : Z -> Prop) K' ro' arrays' :
  let base := call_machine c in let lf := lc_frame l in let f := lf_fn lf in let pm := lo_place (layout_of md) f in
  let inner := SelectImport.invoke b xs (lc_mem l) u k in let child := call_machine inner in
  let links := frame_link rc parent :: ls in let F := import_context md c l site b k child links K ro arrays in
  let pop := import_pop (site_args site) in
  let D := SelectStubRoots.snapshot md (waiting_calls l site) links c inner (SelectRuntime.registered_frame w) loan K in
  let W := SelectRuntime.rebind w D in
  program_ok md ge -> SelectRuntime.ready w md c -> open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  frame_ready l -> SelectLocalState.live w md c l before ->
  local_objects f = [] ->
  Forall (fun p => local_objects (lf_fn (fst p)) = [] /\ lf_locals (fst p) = []) (lc_callers l) ->
  external_site ge (config_of (layout_of md) l) site ->
  map_option (arg_x ge (view pm (lf_store lf))) (site_args site) = Some xs -> LinkedIR.accepted OutsideStep ge site xs (lc_mem l) o m ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> frame_link rc parent <> 0 -> home_of pm rc dest ->
  site_result site = binding_of rc dest ->
  active_frame w md os a c parent l before -> backed c before ->
  suspended md base (lc_callers l) parent before ls rc entry entry ->
  stack entry + 8 + pop = get_reg S64 RBP entry - depth rc -> 0 <= pop <= stack_slack - 16 ->
  thunk_saves entry child -> tls child = tls base -> top_link base child = top_link entry entry ->
  chain md base (waiting_calls l site) entry child links -> SelectLibraryLocals.prior_frames w md c l parent before ls K ro ->
  retained_on w md c l child K ro arrays -> SelectRuntime.origin_links w rt ->
  (forall x, stack entry - 24 <= x < stack base + 8 -> ~ loan x) ->
  SelectFramedSafety.valid_context w F inner ->
  bytes y = bytes v -> mapped y = mapped v -> get_reg S64 RBP y = get_reg S64 RBP child ->
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) y = get_reg S64 (home_register r) child) ->
  top_link child v = top_link child child -> callers_linked W base child v ->
  caller_registers m y K' ro' (type_of rc dest) k o ->
  (forall p, o = Ret (WPtr p) -> SelectRuntime.home_lower W K' m ro' y (get_reg S64 RCX y) (ptr_cap p)) ->
  SelectContext.retained W base m v K' ro' arrays' -> SelectRuntime.lock_state W (bytes v) (tls base) = SelectRuntime.released ->
  backed c v -> SelectRuntime.word_at v (tls base) = limit base ->
  SelectFramedSafety.returned_slots W F inner v K' m -> holds D W inner m v K' ro' arrays' ->
  History.paid w (lc_mem l) m ->
  forall receipt : Memory.mem -> Prop, receipt m ->
  saved_words entry y /\ LibraryReceipt.back_at receipt (allow_locals:=true) (result:=result) w md os a ge c parent rc dest pop pc l site (unwind entry y).
Proof.
  intros base lf f pm inner child links F pop D W Program Ready Reach Replay Control Live Decls Empty Site Args Safe Plan Ctx Framed NZ Home Res
    State Map Suspended SP Room Saves TLS Head Chain Frames Prior Origins Away Context BY MY BP Regs Top
    Child Words Root Heap Lock Back Limit Slots Held Reserve.
  refine (LibraryReceipt.restore_delivery (extra:=nil) (allow_locals:=true) (result:=result) w md os a ge c l site b xs o m u entry parent before
    pl rc ls K ro arrays dest k pc v y loan K' ro' arrays' Program Ready Reach Replay Control Live _ _ Site Args Safe Plan Ctx Framed NZ Home Res
    State Map Suspended SP Room Saves TLS Head Chain Frames Prior Origins Away Context BY MY BP Regs Top
    Child Words Root Heap Lock Back Limit Slots Held _).
  - intros d (idx & fr & pd & name & n & At & Member & _).
    apply nth_error_In in At. apply Forall_forall with (x:=(fr,pd)) in Empty; [|exact At].
    cbn [fst] in Empty. rewrite (proj1 Empty) in Member. contradiction.
  - contradiction.
  - assert (Flat : flat_map (fun p => lf_locals (fst p)) (lc_callers l) = []).
    { clear - Empty. induction Empty as [|p rest [_ Nil] More IH]; [reflexivity|]. cbn [flat_map]. now rewrite Nil. }
    unfold balance. rewrite Flat,(proj1 (proj2 Control) Decls).
    exact (proj2 Reserve c [] ltac:(intros obj H; contradiction)).
Qed.
