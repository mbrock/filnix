(** The linker can replace a local [[thunk]] with a library call.
    The call still pushes a return address, but the library receives
    the caller's first argument packet directly. *)
From Stdlib Require Import String List ZArith Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Memory Amd64Flow
  Amd64File Amd64Procedure Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation Gimso
  SelectRep SelectStack SelectCall SelectDriver SelectRuntime SelectRetained SelectLiveness SelectEntry SelectInv
  SelectLocal SelectFramed SelectProjection SelectContext SelectFramedSafety OpenIR OpenLocated OpenReplay
  SelectImport SelectImportResult SelectImportRoots SelectImportEntry SelectStubRoots SelectStubLive SelectIndirectLink.
From Backend Require SelectSuspended SelectCrossCaller SelectCrossMap SelectMapOrigin SelectRelease SelectHomes.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require RootProtect RootSaved PacketRoot ProviderRoot ImageOrigin RootTrace RootScan ColdOrigin RootPush.
From Backend Require Import SelectRouting SelectImportLane SelectImportPacket SelectReservation SelectRelease SelectResult.
From Backend Require RootKind RootCarry RootProtect RootDelivery ImageRedirectPacket SelectImportSegment History.
From Backend Require Import SelectMixed SelectMixedWire SelectPacket SelectWire SelectImportRun.
From Backend Require RootCut Ledger RootRecovery BufferedOrigin SelectIndirectExit.
From Backend Require Import SelectTerms SelectCrossEdge FunctionImage Amd64AuditDecode Amd64AuditTransfer Amd64Step Amd64ProcedureLoop SelectFile.
From Backend Require Joint JointInvariant JointFamilies NextChoice ImageViews DirectManifest LibraryOffer LibraryMixed
  LibraryGeneric LibraryChoice ImageRedirect SelectOutsideForm Redirect DeliveryDesign DeliveryGrant CallerCut AdapterCases
  SelectRun BufferEntry ImagePolicy.
From Backend Require BufferedPaid SendCut AdapterFast SplitReturn SplitDelivery.
From Backend Require AdapterThunk ColdLinked ImageBinding.
Local Open Scope string_scope.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Image.
Context {count : nat}.
Context {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable providers : list (name * id).
Let provider := DirectManifest.owner providers.
Let files := NextChoice.image raw provider V.
Let L := NextChoice.links files provider.
Variable i : id.
Variable D : SelectRuntime.footprint.
Variable c : function_call.
Let A := files i.
Let w := ImageViews.active_world V i D.
Let md := program A.
Let ge := env A.
Let sy := Abi.module_symbols md.
Let lo := layout_of md.
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable marks : id -> bool.
Variable root : id.
Variable first : function_call.
Variable Linker : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Variable E : OpenIR.effect.
Hypothesis Leaf : LinkedIR.includes (ColdLinked.framed extra L) E.
Variable evidence : @SendCut.evidence count.
Hypothesis Gates : SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first.
Hypothesis Runtime : JointFamilies.Redirect (extra:=extra) raw locate units relocate V providers library marks.
Hypothesis Entry : JointInvariant.entry (extra:=extra) raw locate units relocate V providers root first i D c BufferedOrigin.ordinary.
Context {result : FileCall.exit_contract} (Local : local_exit result).
Variable os : list (list (list line)).
Variable a : addresses (rt A) (output_lines os).
Variable mode : routing a.
Hypothesis Listing : A = File md (output_lines os) (rt A) a ge (table A).
Hypothesis Policy : policy_of mode = policy_of (SendCut.mode (extra:=extra) raw V providers (JointFamilies.ptr arms) locate units relocate root first evidence Linker Services i D BufferedOrigin.ordinary).
Lemma cross x sig base l site pl rc s u start v p xs zs dest initial :
  let f := lf_fn (lc_frame l) in let args := site_args site in let n := site_name site in
  let symbol := SelectOutsideForm.target n sig in let pc := S p in
  let pop := import_pop args in let k := address_of a pc in
  let lines := (release pop ++ rfast_result rc Registers (channels_of dest))%list in
  let last := (pc + length lines)%nat in
  Joint.choose_route raw units V providers locate relocate library marks i x = Joint.redirect ->
  (E = LinkedIR.E_link_roots extra L \/
    AdapterThunk.reply_for (extra:=extra) raw locate units relocate V providers i D c library marks Joint.redirect x) ->
  Joint.grant_roots (extra:=extra) raw units V providers locate relocate library marks i D c BufferedOrigin.ordinary x ->
  ImageRedirect.request x = Some (n,sig,site_result site,args) -> Redirect.extra raw locate relocate V providers library i x = true ->
  CallerCut.cut (extra:=extra) raw V providers i D BufferedOrigin.ordinary c l site xs ->
  PacketRoot.adapter c = true -> RootCut.current w md os a ge true (RootKind.support w md os a mode) [] c base initial start u ->
  open_reached E md ge c l -> Ledger.account w (call_memory c) (lc_mem l) ->
  open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  resident w md c l u -> SelectLocalState.live w md c l u ->
  limit (call_machine c) <= stack u <= stack (call_machine c) -> honest w (rt A) -> active_frame w md os a base s l u -> SelectInv.frame_ready l ->
  In (IFunc f) md -> SelectSuspended.call_suffix (resume_frame_at site (lc_frame l) (lf_store (lc_frame l))) ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  rc_framed rc = true -> SelectRep.depth rc mod 16 = 0 -> home_of (lo_place lo f) rc dest -> site_result site = binding_of rc dest ->
  call_at l site -> mixed rc s u (view (lo_place lo f) (lf_store (lc_frame l))) (fun lw cap => forall K ro,
    active_demands w md c l u K ro -> home_lower w K (lc_mem l) ro u lw cap) args xs zs ->
  0 <= pop <= stack_slack - 16 -> ImageRedirectPacket.prepared s u args zs k v ->
  (pc < List.length (output_lines os))%nat -> nth_error (output_lines os) p = Some (ins0 "call" [sym symbol]) ->
  label_pc (output_lines os) symbol <> None -> cuts os md p = false ->
  SelectImportSegment.straight md os pc lines -> ordinary_cut os md last ->
  (forall m st, exists y, SelectDriver.site os md y (resume_at l site m st) last) ->
  run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo (cuts os md) (AdapterCases.either E w md os a ge mode c) c (cuts os md p) l p v.
Proof.
  intros f args n symbol pc pop k lines last Route Support Grant Request Extra Caller Adapter Now Actual Account Reach Replay
    Residents Alive Range Honest State Control Member Suffix Plan Ctx Framed Depth Home Res At Given Room Prepared Bound Line Label Open Tail Done Next.
  unfold Redirect.extra in Extra. rewrite Request in Extra.
  destruct (DeliveryGrant.checked_redirect raw locate units relocate V providers library i n sig (site_result site) args Linker Extra)
    as (r & Spec & _ & _ & _ & Find & Global & Free & Tag & Sig & Ret & Params & Fast & _ & _ & Key & BoundOutside & Ext & _).
  destruct (Runtime i D c BufferedOrigin.ordinary x n sig _ _ Route Grant Request Linker) as (r' & Other & _ & _ & Miss & _ & Answer).
  rewrite Spec in Other. injection Other as <-.
  set (b := LibraryGeneric.binding_for ge n r (LibraryMixed.key n r)).
  set (inner := SelectImport.invoke b xs (lc_mem l) v k).
  destruct (AdapterFast.binding ge site r Params Ret) as (Types & Result & _).
  fold n b args in Types,Result.
  assert (Amount : packet_bytes inner = pop).
  { change (reservation (Abi.fast_params (fn_params (callee b))) = reservation (Abi.fast_args args)).
    unfold reservation,typed_locations. now rewrite (mixed_classes _ _ _ _ _ _ _ _ _ Given Types). }
  assert (Site : external_site ge (config_of lo l) site) by (split; [exact (proj1 Control)|split; [exact At|now split]]).
  pose proof (proj1 (proj2 (proj2 (wire_layout (Abi.fast_args args))))) as Even.
  destruct (SplitReturn.push_return (E:=E) Local w md os a ge mode c base l site b pl rc s u start v pc xs zs dest initial
    Adapter Now Actual Account Reach Replay Residents Alive (proj2 Range) Honest State Control Member Suffix Plan Ctx Framed Depth Home Res
    Site (mixed_values _ _ _ _ _ _ _ _ ge Given) Result Types Given Amount Room Even Prepared Bound Tail Done Next)
    as (F & childD & thread & Outer & Cont & Wire & Valid & Reg & Enter & Source & Return).
  pose proof Prepared as (_ & SP & _ & _ & _ & _ & Zero & _ & Low & _). fold pop in SP.
  assert (Budget : limit (call_machine inner) <= stack (call_machine inner) + 2 * pop + import_alloc args + 40).
  { pose proof Enter as (_ & _ & _ & _ & _ & Limit & _). rewrite Outer in Limit.
    change (limit (call_machine inner) = limit (call_machine c)) in Limit. rewrite Limit.
    change (limit (call_machine c) <= stack (push_address v k) + 2 * pop + import_alloc args + 40).
    rewrite pushed_stack by lia. pose proof (import_alloc_nonnegative args). lia. }
  assert (Call : DeliveryDesign.entry w a ge (LibraryChoice.named library i n) md c BufferedOrigin.ordinary site b xs (lc_mem l) k v F).
  { pose proof (AdapterFast.entry raw V providers i D c library site r xs (lc_mem l) k v F Spec ltac:(now rewrite Tag) Params Ret
      ltac:(rewrite Tag;exact Fast) Ext Key (or_introl Zero) (conj Find (conj Global Free)) Cont Budget Wire Valid Enter Source) as H.
    fold provider files A in H. rewrite Listing in H. exact H. }
  specialize (Answer p v site b xs (lc_mem l) F thread childD eq_refl). cbn zeta in Answer.
  fold provider files A in Answer. rewrite Listing in Answer.
  destruct (Answer Call Reg Line Bound Zero) as (service & Foreign & Outside & Step).
  rewrite Open. apply as_tree. rewrite Policy.
  eapply SelectRun.transfer with (accept:=fun y => exists o t,
    LibraryOffer.delivery F (rebind w childD) inner k y o t /\
    E_roots extra ge site xs (lc_mem l) o t /\ E ge site xs (lc_mem l) o t); [exact Line| | | |].
  - destruct (label_pc (output_lines os) symbol) as [dst|] eqn:Found; [|contradiction].
    change (local_call (output_lines os) (Ins "call" None [sym symbol]) = Some dst) in Found.
    exists (Direct dst). split; [unfold file_decode; now rewrite Found|].
    intros z len rights Touch. rewrite file_attempted_direct in Touch.
    change (Some (wrap S64 (stack v-8),8,Write) = Some (z,len,rights)) in Touch.
    pose proof (get_reg_range S64 RSP v) as Span. fold (stack v) in Span. rewrite wrap_small in Touch by lia.
    injection Touch as <- <- <-. left. left. unfold stack_slack in *. intuition lia.
  - change (ImagePolicy.leaves files locate relocate i (ins0 "call" [sym symbol]) v = true).
    unfold ImagePolicy.leaves. fold symbol in Foreign,Outside. now rewrite Foreign,Outside.
  - right. exists service. split; [exact Foreign|]. split; [exact Outside|].
    intros h. destruct (Step h) as [(y & Go & o & t & Delivery & Safe)|Stop]; [|now right].
    left. exists y. split; [exact Go|].
    destruct Support as [Eq|Fresh].
    + exists o,t. split; [exact Delivery|]. split; [exact Safe|]. rewrite Eq. exists O. exact (conj Miss Safe).
    + destruct (ImageBinding.reroutes _ _ _ _ _ _ _ BoundOutside) as (key & Out & AtKey & Native).
      rewrite Ext in AtKey. injection AtKey as <-.
      destruct Key as (_ & serviceKey & Seen & Plain & Other & _). rewrite Ext in Seen. injection Seen as <-.
      change (outside_call files locate relocate i (ins0 "call" [sym symbol]) = Some (LibraryMixed.key n r)) in Out.
      assert (Returned : call_helper (rt A) (symbol_name b) v = Some y).
      { change (file_step (addr (files i)) h p (routed_line files locate relocate i (ins0 "call" [sym symbol])) v =
          Some (Amd64File.Go (S p),y)) in Go.
        unfold routed_line in Go. rewrite Out,external_plt,Plain in Go
          by (try exact Other; try exact Native; exact (proj2 (@external_linked _ _ (addr (files i)) _ _ Ext))).
        unfold helper_result,without_return,runtime_stop in Go.
        change (call_helper (rt (files i)) (LibraryMixed.key n r) v = Some y).
        destruct (call_helper _ _ _) as [z|] eqn:Run; [now inversion Go|].
        destruct (helper_stop _ _ _); [discriminate|]. destruct (helper_resume _ _ _); discriminate. }
      specialize (Fresh site b xs (lc_mem l) k v F thread childD y (conj Route (conj Grant (ex_intro _ sig Request)))).
      cbn zeta in Fresh. fold provider files A in Fresh. rewrite Listing in Fresh.
      destruct (Fresh Call Reg Returned) as (out & mem & GivenBack & FramedReply).
      exists out,mem. split; [exact GivenBack|]. split; [exact (proj1 FramedReply)|].
      change (L ge (site_name site) = None) in Miss.
      apply Leaf. exists O. cbn [ColdLinked.depth]. rewrite Miss. exact FramedReply.
  - intros y (o & t & Delivery & Safe & Effect) _.
    destruct (BufferedPaid.receive (extra:=extra) raw locate units relocate V providers i D c BufferedOrigin.ordinary library provide marks root first l site xs o t
      Gates Entry Caller Member Miss (conj Find (conj Global Free)) Safe) as (Accepted & Paid & Scope & Bank & Pending).
    destruct (Return y o t (conj Effect (proj2 Accepted)) Paid Scope Bank Pending
      (DeliveryDesign.receipt (extra:=extra) w ge site xs (lc_mem l) F childD b k v y o t Delivery Safe)) as (next & Path & Run).
    exists next. split; [exact Path|]. rewrite <- Policy. apply as_tree in Run.
    eapply SelectRun.carry_path with (root:=next); [| | |exact Run|apply rt_refl].
    + auto.
    + intros last' j z _ [Here Now']. split; [reflexivity|]. split; [exact Here|]. left. now exists base.
    + auto.
Qed.
End Image.
End PrivateRoots.
