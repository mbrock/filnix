(** A [[thunk]] reads a function address and calls a library helper.
    If the helper returns, we use its result and memory to advance
    the IR before the thunk restores the caller's registers. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance ExternalMachine.
From Backend Require Import SelectFootprint Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Asm
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines
  Amd64AuditDecode Amd64AuditEffect Located LocatedAllocation Gimso SelectTerms SelectRep SelectFile SelectFragment SelectStack
  SelectReturn SelectCall SelectDriver SelectInv SelectMoves SelectResult SelectRetained SelectProjection SelectInvoke SelectPacket
  SelectJump OpenIR OpenLocated OpenReplay SelectImportRoots SelectThunkExit SelectImportFrame SelectImport
  SelectWire SelectImportPacket SelectImportEntry SelectImportResume SelectImportExit SelectReservation SelectImportLane.
From Backend Require SelectRuntime SelectFramedSafety SelectContext SelectStubRoots SelectCrossMap SelectMixed SelectMixedWire.
From Backend Require SelectLocalState SelectLibraryLocals SelectLibrary ExitHistory.
From Backend Require LibraryOffer LibraryReceipt LibraryMixed.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Outside.
Context {allow_locals : bool}.
Variable L : LinkedIR.links.
Variable OutsideStep leaf : OpenIR.effect.
Hypothesis LinkReply : LibraryMixed.bridge (extra:=extra) L leaf OutsideStep.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (table : LibraryOffer.manifest) (c : function_call).
Let lo := layout_of md.
Let base := call_machine c.
Context {result : FileCall.exit_contract}.

Definition after_import parent rc dest pop resume l site out exit pc (dst : option target) last v :=
  dst = None /\ last = l /\ fragment result a c ge lo (fun jmp here u => jmp = Some (Named out) /\ here = l /\
    fragment result a c ge lo (fun ret at_ret t => ret = Some (Resume resume) /\ at_ret = l /\
      LibraryReceipt.back_at (ExitHistory.trace w (LinkedIR.E_link_roots extra L) (call_memory c)) (allow_locals:=allow_locals) (OutsideStep:=OutsideStep) (result:=result) w md os a ge c parent rc dest pop resume l site t) epilogue exit here u) [ins0 "jmp" [sym out]] (S pc) last v.

Theorem outside_call_run l site b pc u entry parent before pl rc ls K ro arrays dest xs zs out exit resume :
  let lf := lc_frame l in let f := lf_fn lf in let pm := lo_place lo f in
  let k := address_of a (S pc) in let inner := SelectImport.invoke b xs (lc_mem l) u k in let child := call_machine inner in
  let links := frame_link rc parent :: ls in let F := import_context md c l site b k child links K ro arrays in
  let pop := import_pop (site_args site) in
  program_ok md ge -> SelectRuntime.ready w md c -> open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  frame_ready l -> SelectLocalState.live w md c l before -> LibraryReceipt.rows (extra:=extra) allow_locals md ge l site xs ->
  external_site ge (config_of lo l) site -> LibraryOffer.contract_at leaf w a ge table md c site ->
  L ge (site_name site) = None -> ExitHistory.trace w (LinkedIR.E_link_roots extra L) (call_memory c) (lc_mem l) ->
  SelectCrossMap.provenance w md c F inner ->
  LibraryOffer.identified w a ge table site b u -> nth_error (output_lines os) pc = Some fast_line ->
  nth_error (output_lines os) (S pc) = Some (ins0 "jmp" [sym out]) ->
  label_pc (output_lines os) out = Some exit ->
  line_at a (caller_pc entry) = Some resume -> limit base <= stack entry + 8 + pop ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> frame_link rc parent <> 0 -> home_of pm rc dest -> site_result site = binding_of rc dest ->
  active_frame w md os a c parent l before -> backed c before ->
  suspended md base (lc_callers l) parent before ls rc entry entry ->
  stack entry + 8 + pop = get_reg S64 RBP entry - depth rc -> thunk_saves entry child ->
  stack child + 8 + pop + import_alloc (site_args site) + 24 = stack entry -> import_room (site_args site) = true ->
  SelectMixed.mixed rc parent before (view pm (lf_store lf)) (SelectRuntime.home_lower w K (lc_mem l) ro child) (site_args site) xs zs ->
  SelectMixedWire.packet (Abi.fast_args (site_args site)) zs child (stack child+8) ->
  stack child mod 16 = 8 -> backed c child ->
  limit child = limit base -> tls child = tls base ->
  retained_on w md c l child K ro arrays -> SelectRuntime.lock_state w (bytes child) (tls base) = SelectRuntime.released ->
  chain md base (waiting_calls l site) entry child links -> top_link base child = top_link entry entry ->
  SelectLibraryLocals.prior_frames w md c l parent before ls K ro -> Forall2 (waiting w md K (lc_mem l) ro child) (waiting_calls l site) links ->
  waiting_arrays w md K (lc_mem l) ro child (waiting_calls l site) links ->
  SelectStubRoots.local_rows md (waiting_calls l site) links (lc_mem l) K base entry ->
  callers_linked w base child child -> registered w child links (SelectContext.saved F) ->
  SelectRuntime.origin_links w rt -> SelectFramedSafety.context_slots w base K (lc_mem l) child (stack child+8) ->
  SelectFramedSafety.valid_context w F inner /\ SelectContext.entered F w inner /\
  fragment result a c ge lo (after_import parent rc dest pop resume l site out exit pc) [fast_line] pc l u.
Proof.
  intros lf f pm k inner child links F pop Program Ready Reach Replay Control Live Local Site Honest Miss Before Origin Link Here Jump Label Addr Floor
    Plan Ctx Framed NZ Home Res State Map Suspended SP Saves SizeEq CheckRoom Given Packet Align Back Limit TLS Heap Lock Chain Top Frames All Arrays Rows Linked Trace Origins Scan.
  set (D := SelectFramedSafety.suspend md (waiting_calls l site) links c inner (SelectRuntime.registered_frame w) K).
  pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)) as High.
  pose proof Link as (_ & _ & _ & _ & _ & _ & _ & Params & _).
  pose proof (proj1 (import_inputs _ _ _ _ _ _ _ _ _ Given Params)) as Pop.
  destruct (import_bounds _ _ _ _ _ CheckRoom Pop Floor eq_refl SizeEq) as (EntryLow & Low & Fits & Depth).
  rewrite <- Limit in Low,Depth.
  assert (Room : 0 <= pop <= stack_slack - 16).
  { unfold import_room in CheckRoom. apply Z.leb_le in CheckRoom. pose proof (import_alloc_nonnegative (site_args site)). unfold pop. lia. }
  pose proof (LibraryOffer.admit_import w md a ge table c l site b pc u entry links K ro arrays rc parent before xs zs
    Program Ready Reach Replay Link Here (ex_intro _ out Jump) Given Packet Fits Depth Low Align Back Limit TLS Heap Lock Chain Top All
    Arrays Linked Trace Scan Origin) as Entry.
  assert (Borrow : forall x, lent inner x -> x < stack entry - 24 \/ tls base <= x < tls base+24 \/ cc base x).
  { intros x [Loan|Loan].
    - left. change (limit child - stack_slack <= x < stack child + 8 + 8 * snd (fst
        (typed_locations (Abi.fast_params (fn_params (callee b))) Plan.Registers))) in Loan.
      unfold typed_locations in Loan. rewrite (SelectMixed.mixed_classes _ _ _ _ _ _ _ _ _ Given Params) in Loan.
      unfold pop,import_pop,reservation,typed_locations,stack_bytes,sixteen in Fits.
      clear -Loan Fits. match type of Fits with context [?n / 2] =>
        pose proof (Z.div_mod n 2 ltac:(discriminate)); pose proof (Z.mod_pos_bound n 2 ltac:(lia)) end. lia.
    - right. unfold cc. now rewrite <- TLS. }
  assert (Away : forall x, stack entry - 24 <= x < stack base + 8 -> ~ lent inner x).
  { pose proof (limit_apart w md c base base [] [] Ready (chain_nil _ _ _)) as Apart.
    intros x X Loan. fold base in Apart. destruct (Borrow x Loan) as [LowX|[TLSX|Inline]]; try lia.
    exact (proj2 (proj2 (SelectRuntime.initial_cc _ _ _ Ready) x Inline) ltac:(fold base; lia)). }
  destruct (SelectStubRoots.register_call w md c inner l _ entry (frame_link rc parent) ls K ro arrays (lent inner) Ready Heap Chain Top All
    eq_refl Rows Trace
    ltac:(fold base child; lia) TLS ltac:(intros x H; destruct (Borrow x H); [left; lia|right; now right])
    ltac:(intros x X; apply Away; fold base in X; lia)) as ([thread Confined] & Number & Caches & Hide & Alive).
  specialize (Honest _ _ _ _ _ _ thread D Entry). destruct Entry as (_ & _ & _ & _ & _ & _ & Valid & Enter & _).
  assert (Reg : registered_at w thread inner F D).
  { split; [|split; [intros; reflexivity|split; [intros; reflexivity|split; [intros; reflexivity|split; intros; reflexivity]]]].
    split; [exact Confined|]. split; [exact Number|]. split; [exact Caches|].
    pose proof Enter as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Current & Space & _).
    destruct (outside_at _ _ _ _ _ _ _ _ Heap) as [_ Prior Old _]. split.
    - intros x cap [A|A]; [exact (Prior x cap A)|exact (Current x cap A)].
    - split; [|exact (conj Hide Alive)]. intros x [A|[A _]]; [exact (Old x A)|exact (Space x A)]. }
  specialize (Honest Reg).
  split; [exact Valid|]. split; [exact Enter|].
  destruct Link as ((spec & _ & _ & _ & _ & Word & Exact & _) & _ & _ & _ & _ & _ & Ret & _ & _ & _ & Symbol & Access &
    (Outside & key & Name & Reporter & Check & Same)).
  rewrite Word,Exact in Name. injection Name as <-.
  assert (AddrOf : effective_address (mkAddress RSI 0) u = get_reg S64 RSI u).
  { unfold effective_address. cbn [address_base address_displacement]. rewrite Z.add_0_r. apply wrap_small,get_reg_range. }
  split.
  { exists (Extra (Indirect (mkAddress RSI 0))). split; [reflexivity|]. intros p z r [Read|[_ Write]].
    - injection Read as <- <- <-. right. left. right. right. right. split; [reflexivity|]. split; [reflexivity|].
      exists (site_name site),(get_reg S64 RSI u - 16). split; [exact Symbol|]. right. right. left. cbn [access_address]. lia.
    - change (Some (wrap S64 (stack u - 8),8,Syntax.Write) = Some (p,z,r)) in Write.
      assert (Push : stack child = wrap S64 (stack u - 8)).
      { change (stack (push_address u k) = wrap S64 (stack u - 8)).
        unfold stack,push_address. rewrite get_set_reg_same by easy. apply wrap_wrap. }
      rewrite <- Push in Write. injection Write as <- <- <-. left. left. fold base. intuition lia. }
  intro h.
  unfold SelectRuntime.word_at in Word.
  rewrite (indirect_external a h pc fast_line (mkAddress RSI 0) u (symbol_name b) eq_refl
    ltac:(now rewrite AddrOf) ltac:(now rewrite AddrOf) ltac:(rewrite AddrOf; now rewrite Word)),Reporter.
  apply String.eqb_neq in Check. rewrite Check. unfold helper_result.
  destruct (call_helper rt (symbol_name b) u) as [v|].
  2: { destruct Honest as (why & Stop & Allowed). unfold without_return,runtime_stop. rewrite Stop. now left. }
  destruct Honest as (o & m & Delivery & Reply).
  pose proof (LibraryMixed.forget L leaf OutsideStep LinkReply _ _ _ _ _ _ Reply) as Effect.
  destruct (LibraryMixed.through (extra:=extra) _ _ _ _ _ _ _ _ _ Miss Before Effect) as (Old & _ & After & _).
  pose proof (LibraryMixed.accept L leaf OutsideStep LinkReply _ _ _ _ _ _ Miss (conj Reply (proj2 Old))) as Safe.
  pose proof (SelectLibrary.library_preserves w _ _ _ _ _ _ (PrivateHeap.effect_arguments _ _ _ _ _ _ _ Effect)) as Reserve.
  assert (ReturnType : fn_ret (callee b) = type_of rc dest).
  { rewrite Ret,Res. destruct dest as [[[d|]|d]|p d|x y]; reflexivity. }
  destruct Delivery as (K' & ro' & arrays' & _ & (_ & _ & BP & Regs & Head) &
      Child & (Words & Root) & New & Lock' & Back' & Limit' & Slots & Held).
  change (FileCall.returned_words K' ro' m inner k v o) in Words.
  unfold FileCall.returned_words in Words. change (call_function inner) with (callee b) in Words.
  rewrite ReturnType in Words.
  assert (Result : FileCall.registers K' ro' m (type_of rc dest) k v o).
  { destruct dest as [[[d|]|d]|p d|x y]; cbn [type_of result_type destination_type] in Words |- *;
      try destruct (temp_is_w rc d); exact Words. }
  destruct (LibraryReceipt.resume_delivery (extra:=extra) (allow_locals:=allow_locals) (result:=result) w md os a ge c l site b xs o m u entry parent before pl rc ls K ro arrays dest k resume
    v v (lent inner) K' ro' arrays' Program Ready Reach Replay Control Live
    Local Effect
    Site (SelectMixed.mixed_values _ _ _ _ _ _ _ _ _ Given)
    Safe Plan Ctx Framed NZ Home Res State Map Suspended SP Room Saves TLS Top Chain Frames Heap Origins Away Valid
    eq_refl eq_refl BP Regs Head Child (or_introl Result) ltac:(intros p Eq; subst o; exact Root) New Lock' Back' Limit' Slots Held Reserve
    (ExitHistory.trace w (LinkedIR.E_link_roots extra L) (call_memory c)) After) as [Saved Done].
  exists l. split; [apply rt_refl|]. left. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  apply jump_line with (last:=l); [now exists exit|apply rt_refl|]. split; [reflexivity|]. split; [reflexivity|].
  pose proof (get_reg_range S64 RSP child) as Nonneg. fold (stack child) in Nonneg.
  eapply conclude; [exact (return_to_caller a c ge lo l exit resume entry v ltac:(lia) ltac:(fold base; lia) Saved Addr)|].
  intros dst last t (-> & -> & ->). split; [reflexivity|]. split; [reflexivity|exact Done].
Qed.
End Outside.
End PrivateRoots.
