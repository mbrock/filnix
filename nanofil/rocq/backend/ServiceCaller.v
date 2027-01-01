(** A generic call saves the caller before the helper chooses a result.
    The saved frame belongs to the reached instruction, and the copy
    starts at the address immediately after its indirect call. *)
From Stdlib Require Import String List ZArith Bool Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics Machine Steps Walk Single ExternalMachine Identity.
From Backend Require Import Asm Text Plan Layout Regs Amd64Word Amd64Machine Amd64Flow Amd64File
  Amd64Compiled Amd64AuditCompiler Amd64Labels Amd64StaticUsesLines Amd64ProcedureLoop Amd64LoopGuard
  Located LocatedAllocation LocatedLive LocatedNeed Gimso SelectTerms SelectRep SelectStack SelectCall
  SelectDriver SelectRuntime SelectInv SelectRetained SelectProjection SelectFramedSafety SelectImport
  SelectImportEntry SelectImportRoots SelectImportResult SelectImportLane SelectStubRoots SelectAdapterCopy
  SelectRouting OpaqueService ServiceRequest.
From Backend Require ServiceReply ServiceBack ServiceBoundary ServiceReach ServiceTyped ServiceReplay
  SelectTyped SelectSuspended SelectFamilies SelectRoutes SelectWindows SelectDynamicForm SelectDynamicWindow
  SelectGenericSetup SelectGenericSend SelectAdapterCall SelectLibrary OpaqueSite OpaqueRoute
  PrivateHeap ExitHistory SharedExit BufferedOrigin PacketRoot.
From Backend Require SelectIndirectFrame SelectIndirectEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma located extra svc L md ge c l q :
  SelectInv.program_ok md ge -> SelectTyped.inputs_ok md c ->
  ServiceTyped.reached extra svc (ServiceTyped.checked extra svc L) md ge c l ->
  lf_at (lc_frame l) = source q ->
  (exists state, invariant needed (layout_of md) md state l) /\ LocatedMemory.canonical_memory (lc_mem l) /\
  SelectSuspended.call_suffix (resume_frame_at (ServiceRequest.continuation l q) (lc_frame l) (lf_store (lc_frame l))).
Proof.
  intros (V & Plain & Reads & Env) Input (fuel & init & first & Neg & Start & Path) At.
  destruct (ServiceReplay.allocated extra svc _ md V Plain Reads _ _ _ _ _ _ _ (proj1 Env) (proj1 Input) Start l Path)
    as (state & log & Run & Track & Inv & _).
  pose proof (SelectTyped.bindings_inputs md V ge c fuel init first Env Input Start init (rt_refl _ _ _)) as Initial.
  assert (Bytes : LocatedMemory.canonical_memory (c_mem init)).
  { destruct Start as (fr & st & _ & _ & -> & _). exact (proj1 (proj2 Input)). }
  pose proof (proj1 (ServiceTyped.bindings extra svc _ (ServiceTyped.checked_boundary extra svc L) _ _ _ _ _ V Env Run Bytes Initial)) as Canon.
  split; [now exists state|]. destruct Inv as [g old st ls why pt cs ds m t D M Stack Scope Cov A].
  split; [exact Canon|]. cbn [lc_frame lf_at] in At. subst pt.
  inversion Scope as [| |b k ins Find Reach Rest Limit Names]; subst.
  exists b,(firstn k (b_insts b)),(code q),(rest q). split; [exact (proj1 (find_block_in _ _ _ Find))|].
  split; [rewrite <- Rest; symmetry; apply firstn_skipn|]. split; [exact I|].
  cbn. congruence.
Qed.

Lemma window md os x ord eb off op idx dst p sig args size cells need results first :
  let rc := context x in let block := eb_label eb in let cx := rc_cx rc in
  let pc := (first + length (SelectGenericSetup.setup rc args))%nat in
  let lines := copy_lines rc dst (special_label cx "exc") (local_label cx block (decimal idx) "retok")
    (local_label cx block (decimal idx) "done") in
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> SelectDriver.action x = Instruction ord eb off op ->
  SelectDynamicForm.decode op = Some (idx,dst,p,sig,args,size,cells,need,results) ->
  SelectFamilies.fam_dynamic_for true md x = true ->
  placed_at (output_lines os) (start os x) (emitted x) ->
  label_pc (output_lines os) (local_label cx block (decimal idx) "generic") = Some first ->
  rc_framed rc = true /\ depth rc mod 16 = 0 /\ dynamic_home (SelectFamilies.placement_of x) rc dst /\
  Abi.call_signature (binding_of rc dst) args = Some sig /\ (length args <= 32)%nat /\
  nth_error (output_lines os) pc = Some SelectAdapterCall.generic_line /\ (S pc < length (output_lines os))%nat /\
  placed_at (output_lines os) (S pc) lines /\ SelectWindows.finish os x = (S pc + length lines)%nat /\
  forall j, (S pc <= j < SelectWindows.finish os x)%nat -> cuts os md j = false.
Proof.
  intros rc block cx pc lines Built Unique Item Act Dec Ok Placed Label.
  unfold SelectFamilies.fam_dynamic_for,SelectDynamicForm.admits in Ok. rewrite Act,Dec in Ok.
  destruct (nth_error _ _); [|discriminate]. apply andb_true_iff in Ok as [_ Ok].
  destruct (slot _ _); [|discriminate]. destruct (Abi.call_signature _ _) as [actual|] eqn:Signature; [|discriminate].
  rewrite !andb_true_iff,!Z.eqb_eq in Ok.
  destruct Ok as [[[[[[[[[[[[[[Linked Depth] Dest] Input] Pointer] Aux] Source] Eq] Low] High] Dispatch] Emitted] Free] Single] Paths].
  subst actual. destruct (SelectMemoryALU.same_lines _ _) as [Slow|]; [|discriminate].
  destruct (SelectDynamicWindow.slow_window os md x _ _ (eb_label eb) idx args dst Built Unique Item Slow Free Placed)
    as (Generic & Setup & Tail & Bound & End & Open).
  unfold cx,block,rc in Label. rewrite Label in Generic. injection Generic as Eq. subst first.
  split; [exact Linked|]. split; [exact Depth|]. split.
  { pose proof (SelectFamilies.import_destination_spec _ _ Dest) as H.
    pose proof (proj2 (proj2 (SelectDynamicForm.decode_spec _ _ _ _ _ _ _ _ _ _ Dec))) as Channel.
    destruct dst as [|[|] name|]; contradiction || exact H. }
  split; [reflexivity|]. split.
  { unfold SelectFamilies.dynamic_packet in Input. rewrite !andb_true_iff in Input. exact (proj1 (Nat.leb_le _ _) (proj1 (proj1 Input))). }
  split; [exact (proj1 (SelectRoutes.placed_cons _ _ _ _ (proj2 (SelectRoutes.placed_split _ _ _ _ Setup))))|].
  split; [exact Bound|]. split; [exact Tail|]. split; [exact End|].
  intros j H. apply Open. split; [|exact (proj2 H)]. exact (Nat.le_trans _ pc _ (Nat.le_add_r _ _) (Nat.le_trans _ _ _ (Nat.le_succ_diag_r _) (proj1 H))).
Qed.

(** The offer precedes the runtime reply. The helper must deliver the
    result to this caller's projection, using the same event for the
    allocated step and for the return memory. *)
Theorem selected extra svc L w md os {rt} (a : addresses rt (output_lines os)) ge (route:routing a)
    c l ir q b parent before oldpc u x ord eb off op idx dst p sig size cells need results first tag y leaf :
  let s := ServiceRequest.continuation l q in let rc := context x in let lf := lc_frame l in
  let pc := (first + length (SelectGenericSetup.setup rc (args q)))%nat in
  let k := address_of a (S pc) in let inner := invoke b (actual q) (lc_mem l) u k in
  let lo := layout_of md in let E := ServiceBoundary.effect extra svc L in
  let result := SharedExit.at_label_by (ServiceBoundary.runs extra svc L) E w ge c in
  let R := fun lw cap => forall K ro, active_demands w md c l before K ro -> home_lower w K (lc_mem l) ro before lw cap in
  ServiceReach.cut extra svc L md ge w os a true (services route w md) [] c l oldpc before ->
  ExitHistory.trace w E (call_memory c) (lc_mem l) -> honest w rt -> frame_ready l ->
  active_frame w md os a c parent l before -> lc_callers l = [] ->
  (local_objects (lf_fn lf) <> [] -> 2^47 <= fst (local_space w) /\ stable w /\
    PrivateHeap.registered extra (lc_mem l) /\ InitialCaps.sources_ok ge (actual q) (lc_mem l)) ->
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> lf_fn lf = fn x -> SelectDriver.action x = Instruction ord eb off op ->
  SelectDynamicForm.decode op = Some (idx,dst,p,sig,args q,size,cells,need,results) ->
  SelectFamilies.fam_dynamic_for true md x = true -> dest q = binding_of rc dst ->
  placed_at (output_lines os) (start os x) (emitted x) ->
  label_pc (output_lines os) (local_label (rc_cx rc) (eb_label eb) (decimal idx) "generic") = Some first ->
  OpaqueSite.early lo l ir -> at_lower ge ir q ->
  evaluated ge ir q ->
  SelectGenericSetup.prepared parent before u (base q) (args q) ->
  SelectGenericSend.packet_at c R u 0 (buffer_args (args q)) (actual q) ->
  reaches route c pc u -> stays route SelectAdapterCall.generic_line u -> 16 <= base q < 2^48 ->
  OpaqueRoute.tagged u (base q) tag -> tag <> sig -> OpaqueRoute.service a u (base q) tag sig (symbol_name b) ->
  SelectFamilies.fam_return y = true ->
  SelectDriver.site os md y (resume_at l s (lc_mem l) (lf_store lf)) (SelectWindows.finish os x) ->
  stays_on route (emitted y) -> BufferedOrigin.fixed_buffer c = false -> PacketRoot.adapter c = false ->
  exists F thread D, offered_indirect w md a c s inner pc F false /\ registered_generic w thread inner F D /\
    forall o m e v, let event := reply q o m in
    call_helper rt (symbol_name b) u = Some v ->
    OpaqueService.returns extra svc ge ir event e ->
    (m_regions m = m_regions (lc_mem l) \/ exists ptr, free_res ptr (lc_mem l) = Some (ok,m)) ->
    SelectLibrary.library_delivery F (rebind w D) inner k v s o m ->
    run_by route (OutsideStep:=E) FileCall.owned result ge lo (cuts os md)
      (fun _ z j t => exists next, lstep_with extra E svc ge lo (Some event) z next /\
        run_by route (OutsideStep:=E) FileCall.owned result ge lo (cuts os md) leaf c false next j t)
      c (cuts os md (S pc)) l (S pc) v.
Proof.
  intros s rc lf pc k inner lo E result R Cut Trace Honest Control State Empty Laws Built Unique Item Fn Act Dec Ok Res
    Placed Label Early Lower Args (Map & TLS & Base & Size & Bytes & Regs) Packet Reach Stay Range Tag Miss Slot Ret Site On Fixed Adapter.
  pose proof Cut as [Ready _ _ Path Replay Back _ (K & ro & arrays & Heap & Homes & [Active _] & Older & Slots & Lock) Program Local _].
  assert (At : lf_at lf = source q).
  { destruct Early as (st & _ & ->). exact (proj1 (proj2 Lower)). }
  assert (Invoke : invocation_at l s) by (exists (code q); split; [exact At|right; now exists (operand q)]).
  destruct (located extra svc L md ge c l q Program (SelectTyped.fixed_inputs w md c (proj1 Program) Ready) Path At)
    as (Live & Canon & Suffix).
  destruct (window md os x ord eb off op idx dst p sig (args q) size cells need results first Built Unique Item Act Dec Ok Placed Label)
    as (Framed & Depth & Home & Sig & Len & Line & Bound & Tail & End & Inside).
  destruct (SelectWindows.item_facts md x Item) as (Index & _ & Plan & Ctx & _).
  rewrite <- Fn in Index,Plan,Ctx. apply nth_error_In in Index.
  assert (Place : lo_place lo (lf_fn lf) = SelectFamilies.placement_of x).
  { change (function_placement (Abi.module_symbols md) (lf_fn lf) = SelectFamilies.placement_of x).
    unfold function_placement. rewrite Plan,Ctx,Fn. reflexivity. }
  rewrite <- Place in Home. fold rc in Sig. rewrite <- Res in Sig.
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Count).
  destruct (SelectIndirectFrame.protect_at w md os a ge c l s b (lowered x) rc parent before ls K ro arrays u k (symbol_name b) (actual q) false
    Program Ready Honest Live Invoke State Local Homes Index Suffix Plan Ctx Framed Depth Chain Count Heap Active Older Back Slots Lock
    ltac:(unfold stack_slack; cbn; lia) eq_refl Map ltac:(rewrite Z.add_0_r; apply Regs; now left) TLS Bytes
    (Regs RBP (or_intror (or_introl eq_refl))) ltac:(intros r [<-|[<-|[<-|[<-|[<-|[]]]]]]; apply Regs; cbn; auto 8))
    as (Saved & Child & Pos & Align & Low & Back' & Prior & Clear & Context & [thread Reg] & Typed & Apart & Meta & Away & Strict & Past & Rows & Pages & Frames & All & Demands).
  pose proof (SelectIndirectEntry.relocate _ _ _ _ _ _ _ R (fun lw cap H => H _ ro Demands) _ _ _ Packet) as Sent.
  destruct (SelectIndirectEntry.admit_at w md ge a c l s b pc (frame_link rc parent::ls) K ro arrays u (symbol_name b) (actual q) thread _
    rc parent before (fr_env (c_frame ir)) [] false Program Ready Canon (conj (proj1 Replay) (proj1 (proj2 Replay)))
    Bound Line I (conj Len (conj Size Sent)) Child Low Align Back' Prior Clear Context Reg Typed Apart Meta Strict Past Rows Pages)
    as [Offer Registered].
  do 3 eexists. split; [exact Offer|]. split; [exact Registered|]. intros o m e v event Called Reply Op Delivery.
  assert (Sources : forall d, saved_row (waiting_calls l s) d -> InitialCaps.sources_ok ge (map WPtr extra ++ actual q) (lc_mem l)).
  { intros d (j & fr & pd & z & n & Found & Member & _).
    unfold waiting_calls in Found. rewrite Empty in Found. destruct j as [|[|j]]; try discriminate.
    injection Found as <- <-. destruct (Laws ltac:(intro Nil; change (In (z,n) (local_objects (lf_fn lf))) in Member; now rewrite Nil in Member)) as (_ & _ & Roots & Src).
    exact (PrivateHeap.sources _ _ _ _ Roots Src). }
  assert (AtEnd : cuts os md (SelectWindows.finish os x) = true).
  { destruct Site as (Y & _ & _ & Match). apply (SelectWindows.cut_member os md y _ Y). left.
    destruct (SelectFamilies.exit_spec _ Ret) as (n & block & j & Action & _).
    unfold matches in Match. rewrite Action in Match. exact (proj1 Match). }
  rewrite End in Inside,Site,AtEnd.
  exact (ServiceBack.direct extra svc L w md os a ge route c l ir event e b parent before oldpc (lowered x) rc ls K ro arrays u v dst pc tag sig
    (special_label (rc_cx rc) "exc") (local_label (rc_cx rc) (eb_label eb) (decimal idx) "retok")
    (local_label (rc_cx rc) (eb_label eb) (decimal idx) "done") y leaf Cut Trace Honest Control
    (fun H => conj (proj1 (Laws H)) (proj1 (proj2 (Laws H)))) Plan Ctx Framed Home Res State Saved Pos Child Prior Away Frames Sources
    Context Early Reply Op Reach Line Stay Range Base Sig Tag Miss Slot Called Delivery Built Unique Tail Inside Ret Site AtEnd Empty On Fixed Adapter).
Qed.

(** The offer and registration precede the case split on the helper.
    A successful helper supplies one memory for both the delivered
    packet and the service step. A failed helper cannot reach the copy
    by falling through the call. *)
Theorem dispatch extra svc L w md os {rt} (a : addresses rt (output_lines os)) ge (route:routing a)
    c l ir q b parent before oldpc u x ord eb off op idx dst p sig size cells need results first tag y leaf :
  let s := ServiceRequest.continuation l q in let rc := context x in let lf := lc_frame l in
  let pc := (first + length (SelectGenericSetup.setup rc (args q)))%nat in
  let k := address_of a (S pc) in let inner := invoke b (actual q) (lc_mem l) u k in
  let lo := layout_of md in let E := ServiceBoundary.effect extra svc L in
  let result := SharedExit.at_label_by (ServiceBoundary.runs extra svc L) E w ge c in
  let R := fun lw cap => forall K ro, active_demands w md c l before K ro -> home_lower w K (lc_mem l) ro before lw cap in
  ServiceReach.cut extra svc L md ge w os a true (services route w md) [] c l oldpc before ->
  ExitHistory.trace w E (call_memory c) (lc_mem l) -> honest w rt -> frame_ready l ->
  active_frame w md os a c parent l before -> lc_callers l = [] ->
  (local_objects (lf_fn lf) <> [] -> 2^47 <= fst (local_space w) /\ stable w /\
    PrivateHeap.registered extra (lc_mem l) /\ InitialCaps.sources_ok ge (actual q) (lc_mem l)) ->
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> lf_fn lf = fn x -> SelectDriver.action x = Instruction ord eb off op ->
  SelectDynamicForm.decode op = Some (idx,dst,p,sig,args q,size,cells,need,results) ->
  SelectFamilies.fam_dynamic_for true md x = true -> dest q = binding_of rc dst ->
  placed_at (output_lines os) (start os x) (emitted x) ->
  label_pc (output_lines os) (local_label (rc_cx rc) (eb_label eb) (decimal idx) "generic") = Some first ->
  OpaqueSite.early lo l ir -> at_lower ge ir q ->
  evaluated ge ir q ->
  SelectGenericSetup.prepared parent before u (base q) (args q) ->
  SelectGenericSend.packet_at c R u 0 (buffer_args (args q)) (actual q) ->
  reaches route c pc u -> stays route SelectAdapterCall.generic_line u -> 16 <= base q < 2^48 ->
  OpaqueRoute.tagged u (base q) tag -> tag <> sig -> OpaqueRoute.service a u (base q) tag sig (symbol_name b) ->
  SelectFamilies.fam_return y = true ->
  SelectDriver.site os md y (resume_at l s (lc_mem l) (lf_store lf)) (SelectWindows.finish os x) ->
  stays_on route (emitted y) -> BufferedOrigin.fixed_buffer c = false -> PacketRoot.adapter c = false ->
  exists F thread D, offered_indirect w md a c s inner pc F false /\ registered_generic w thread inner F D /\
  match call_helper rt (symbol_name b) u with
  | Some v => ServiceReply.contract extra svc w md a ge c l q b pc u ->
    (forall h, file_step a h pc SelectAdapterCall.generic_line u = Some (Go (S pc),v)) /\
    exists o m e, let event := reply q o m in
      OpaqueService.returns extra svc ge ir event e /\
      SelectLibrary.library_delivery F (rebind w D) inner k v s o m /\
      run_by route (OutsideStep:=E) FileCall.owned result ge lo (cuts os md)
        (fun _ z j t => exists next, lstep_with extra E svc ge lo (Some event) z next /\
          run_by route (OutsideStep:=E) FileCall.owned result ge lo (cuts os md) leaf c false next j t)
        c (cuts os md (S pc)) l (S pc) v
  | None => forall h v, file_step a h pc SelectAdapterCall.generic_line u <> Some (Go (S pc),v)
  end.
Proof.
  intros s rc lf pc k inner lo E result R Cut Trace Honest Control State Empty Laws Built Unique Item Fn Act Dec Ok Res
    Placed Label Early Lower Args Prep Packet Reach Stay Range Tag Miss Slot Ret Site On Fixed Adapter.
  destruct (selected extra svc L w md os a ge route c l ir q b parent before oldpc u x ord eb off op idx dst p sig
    size cells need results first tag y leaf Cut Trace Honest Control State Empty Laws Built Unique Item Fn Act Dec Ok Res
    Placed Label Early Lower Args Prep Packet Reach Stay Range Tag Miss Slot Ret Site On Fixed Adapter)
    as (F & thread & D & Offer & Registered & Next).
  exists F,thread,D. split; [exact Offer|]. split; [exact Registered|].
  pose proof (proj1 (proj2 (proj2 Prep))) as Base.
  destruct (call_helper rt (symbol_name b) u) as [v|] eqn:Called.
  - intro Rule. destruct (window md os x ord eb off op idx dst p sig (args q) size cells need results first
      Built Unique Item Act Dec Ok Placed Label) as (_ & _ & _ & Sig & _).
    fold rc in Sig. rewrite <- Res in Sig.
    destruct (ServiceReply.success extra svc w md a ge c l q b pc u lo ir tag sig F thread D v Early Lower Args
      (conj Range (conj Base (conj Sig (conj Tag (conj Miss Slot))))) Offer Registered Rule Called)
      as (Step & o & m & e & Reply & Op & Delivery).
    split; [exact Step|]. exists o,m,e. split; [exact Reply|]. split; [exact Delivery|].
    exact (Next o m e v eq_refl Reply Op Delivery).
  - intros h v. destruct (OpaqueRoute.transfer a u _ _ _ _ Range Base Slot) as (op' & _ & _ & Step).
    unfold OpaqueRoute.call_line in Step. apply Z.eqb_neq in Miss. rewrite Miss in Step.
    rewrite Step. exact (ServiceReply.no_return _ _ _ _ _ Called).
Qed.
