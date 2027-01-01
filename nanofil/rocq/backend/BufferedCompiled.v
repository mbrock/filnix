(** A function entered through an adapter can call a fixed function in another file without
    entering a local [[thunk]]. We follow that call to the provider's fast
    entry and restore the private caller when the provider returns. *)
From Backend Require BufferedInvoke RootDelivery History BufferedBase BufferedOrigin BufferedSplitReturn SelectSuspended SelectRelease
  ImageRedirectPacket SelectImportSegment Ledger SelectIndirectExit Joint JointInvariant JointFamilies
  NextChoice ImageViews DirectManifest LibraryOffer ImageRedirect SelectOutsideForm CallerCut SelectRun
  BufferEntry ImagePolicy FastStatic FastOffer FastRoom LiveReturn SendCut PacketChoice FileCuts
  ImageRoutes.
From Stdlib Require Import String List ZArith Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Memory Amd64Flow
  Amd64File Amd64Procedure Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation Gimso
  SelectRep SelectStack SelectCall SelectDriver SelectRuntime SelectRetained SelectLiveness SelectEntry SelectInv
  SelectLocal SelectFramed SelectProjection SelectContext SelectFramedSafety OpenIR OpenLocated OpenReplay
  SelectImport SelectImportResult SelectImportRoots SelectImportEntry SelectStubRoots SelectStubLive SelectIndirectLink.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require Import SelectRouting SelectImportLane SelectImportPacket SelectReservation SelectRelease SelectResult.
From Backend Require Import SelectMixed SelectMixedWire SelectPacket SelectWire SelectImportRun.
From Backend Require Import SelectTerms SelectCrossEdge FunctionImage Amd64AuditDecode Amd64AuditTransfer Amd64Step Amd64ProcedureLoop SelectFile.
Local Open Scope string_scope.
From Backend Require JointPolicy ColdRequest JointReceipt.
From Backend Require ChosenCall.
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
Variable how : BufferedOrigin.binding.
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
Variable evidence : @SendCut.evidence count.
Hypothesis Ordinary : SendCut.ordinary (extra:=extra) raw V providers evidence.
Variable Linker : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Section Loaded.
Variable E : OpenIR.effect.
Hypothesis Erase : LinkedIR.includes E (LinkedIR.E_link_roots extra L).
Hypothesis Exit : SendCut.ordinary_by raw V providers E evidence.
Context {loader : option ColdRequest.snapshot}.
Variable chosen : bool.
Variable route : JointPolicy.policy raw locate relocate V providers i.
Hypothesis Promote : forall origin pc line u accept,
  JointPolicy.request (private:=extra) raw locate units relocate V providers i D how
    (ChosenCall.policy_with (extra:=extra) (loader:=loader) chosen (JointFamilies.ptr arms) raw locate units relocate V providers root first evidence i D) origin pc line u accept ->
  SelectRun.request (policy_of (JointPolicy.mode (private:=extra) raw locate units relocate V providers i D how route Linker (Services i))) origin pc line u accept.
Hypothesis Gates : SendCut.named_with (loader:=loader) (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first.
Hypothesis DReturn : JointReceipt.report_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first E.
Hypothesis DirectChild : JointFamilies.DirectRow_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first i D c how.
Hypothesis Pop : JointFamilies.Pop (extra:=extra) raw V providers.
Hypothesis Entry : JointInvariant.entry_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first i D c how.
Context {result : FileCall.exit_contract} (Local : local_exit result).
Variable os : list (list (list line)).
Variable a : addresses (rt A) (output_lines os).
Variable mode : routing a.
Hypothesis Listing : A = File md (output_lines os) (rt A) a ge (table A).
Hypothesis Policy : policy_of mode = policy_of (JointPolicy.mode (private:=extra) raw locate units relocate V providers i D how route Linker (Services i)).
Lemma cross_by_with inv (rel : function_call -> lconfig -> nat -> machine -> Prop) x sig j pair base l site pl rc s u v p xs zs dest :
  let f := lf_fn (lc_frame l) in let args := site_args site in let n := site_name site in
  let symbol := SelectOutsideForm.target n sig in let pc := S p in
  let pop := import_pop args in let k := address_of a pc in
  let lines := (release pop ++ rfast_result rc Registers (channels_of dest))%list in
  let last := (pc + length lines)%nat in
  ImageRedirect.request x = Some (n,sig,site_result site,args) -> PacketChoice.route raw locate units relocate V providers library i x = true ->
  provider n = Some j -> fast_object (ImageViews.shared_world V) n = Some pair ->
  outside_name md n -> Abi.call_signature (site_result site) args = Some sig ->
  CallerCut.cut (extra:=extra) raw V providers i D how c l site xs ->
  (find_fn ge n = None -> external_target ge n = true -> is_free_name n = false ->
    ChosenCall.sent extra chosen raw V providers i how c site xs (lc_mem l)) ->
  SendCut.image_with (loader:=loader) (extra:=extra) raw V providers locate units relocate root first ->
  FastOffer.clear raw V providers i l ->
  (forall last pos z, rep os md inv c last pos z -> rel c last pos z) ->
  (forall b, let inner := SelectImport.invoke b xs (lc_mem l) v k in
    external_site ge (config_of lo l) site -> fn_ret (callee b) = Abi.result_ret (site_result site) ->
    map fst (fn_params (callee b)) = map arg_class args -> packet_bytes inner = pop -> pop mod 16 = 0 ->
  exists F D thread, outer F = call_machine c /\ continuation F = k /\ wire F = args_of (callee b) /\
    valid_context w F inner /\ registered_at w thread inner F D /\ entered F w inner /\ BufferedOrigin.fast w md c how F inner /\
    forall r o m, LinkedIR.accepted E ge site xs (lc_mem l) o m ->
    History.paid w (lc_mem l) m -> SelectLibraryLocals.scoped (waiting_calls l site) (lc_mem l) m ->
    balance w true c (lc_frame l) (lc_callers l) m ->
    (local_objects f <> [] -> SelectLocalPrefix.declarations (site_rest site) <> [] -> forall low n, fst (local_space w) <= low ->
      SelectLocalSpace.room (low,snd (local_space w)) (lc_mem l) n -> SelectLocalSpace.room (low,snd (local_space w)) m n) ->
    SelectIndirectExit.returned_at F (rebind w D) inner k r site o m true ->
    RootDelivery.advance_by (OutsideStep:=E) a c ge lo (cuts os md) (rep os md inv) result mode l pc r) ->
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
  run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo (cuts os md) rel c (cuts os md p) l p v.
Proof.
  intros f args n symbol pc pop k lines last Request Test Own Object Outside Sig Caller Sent Image Flat Inject Build
    Residents Alive Range Honest State Control Member Suffix Plan Ctx Framed Depth Home Res At Given Room Prepared Bound Line Label Open Tail Done Next.
  destruct (FastStatic.resolve raw locate units relocate V providers library i D x site sig pair j Request Test Own Object Outside)
    as (b & other & point & dst & Row & Target & Named & Ret & Params & Impl & Fast & Route & Link & Found).
  set (inner := SelectImport.invoke b xs (lc_mem l) v k).
  assert (Amount : packet_bytes inner = pop).
  { change (reservation (Abi.fast_params (fn_params (callee b))) = reservation (Abi.fast_args args)).
    unfold reservation,typed_locations. now rewrite (mixed_classes _ _ _ _ _ _ _ _ _ Given Params). }
  assert (Site : external_site ge (config_of lo l) site) by (split; [exact (proj1 Control)|split; [exact At|exact Target]]).
  pose proof (proj1 (proj2 (proj2 (wire_layout (Abi.fast_args args))))) as Even.
  destruct (Build b Site Ret Params Amount Even)
    as (F & childD & thread & Outer & Cont & Wire & Valid & Reg & Enter & Source & Return).
  pose proof Prepared as (_ & SP & _ & _ & _ & _ & Zero & Floor & Low & Access & _). fold pop in SP.
  assert (Push : FileCuts.pushable files i p v) by (unfold FileCuts.pushable; fold A; rewrite Listing; auto).
  assert (Ask : BufferedOrigin.direct_ask w A c how site b xs (lc_mem l) p v F thread childD symbol).
  { unfold BufferedOrigin.direct_ask. cbn zeta. split; [exact Row|]. split; [exact Outside|]. split; [exact Named|].
    split; [exact Ret|]. split; [exact Params|]. split; [exists sig; auto|]. rewrite Listing.
    exact (conj Line (conj Bound (conj Zero (conj Cont (conj Wire (conj Floor (conj Valid (conj Enter (conj Source Reg))))))))). }
  specialize (Sent (proj1 Target) (proj1 (proj2 Target)) (proj2 (proj2 Target))).
  pose proof (FastOffer.chosen (extra:=extra) raw locate units relocate V providers root first Pop evidence chosen E Erase Exit DReturn Image i D c _ other point l site b xs p v F thread childD symbol Flat DirectChild Caller Sent Ask Target Found Route Link Push) as Offer.
  pose proof (ImageRoutes.redirect files locate units relocate i Linker (ins0 "call" [sym symbol]) v symbol other point eq_refl Route) as Foreign.
  destruct (SendCut.live_with (extra:=extra) raw V providers i locate units relocate root first D c _ l site xs Image Entry Caller Target)
    as (_ & _ & Susp).
  rewrite Open. apply as_tree. rewrite Policy.
  eapply SelectRun.transfer with (accept:=fun t => SelectCrossProtect.slots_at (BufferedOrigin.lender c) t /\ exists o z,
    delivered_open_with E F (rebind w childD) (env (files other)) inner k t o z /\ Joint.receipt_by raw V providers E i D l site xs o z); [exact Line| | | |].
  - destruct (label_pc (output_lines os) symbol) as [destpc|] eqn:FoundPC; [|contradiction].
    change (local_call (output_lines os) (Ins "call" None [sym symbol]) = Some destpc) in FoundPC.
    exists (Direct destpc). split; [unfold file_decode; now rewrite FoundPC|].
    intros z len rights Touch. rewrite file_attempted_direct in Touch.
    change (Some (wrap S64 (stack v-8),8,Write) = Some (z,len,rights)) in Touch.
    pose proof (get_reg_range S64 RSP v) as Span. fold (stack v) in Span. rewrite wrap_small in Touch by lia.
    injection Touch as <- <- <-. left. left. unfold stack_slack in *. intuition lia.
  - change (ImagePolicy.leaves files locate relocate i (ins0 "call" [sym symbol]) v = true).
    unfold ImagePolicy.leaves. now rewrite Foreign.
  - apply Promote. left. right. exists other,point. split; [exact Foreign|]. split; [exact Push|]. split.
    + split; [left; left; now exists symbol|]. split; [intros|intros [Bad|Bad]]; discriminate.
    + fold provider files A in Offer. rewrite Listing in Offer. exact Offer.
  - intros y (_ & o & t & Delivery & Receipt) _.
    destruct Receipt as [Accepted Restored].
    destruct (LiveReturn.resume (extra:=extra) raw V providers i D c l site xs o t Susp
      (conj (conj (Erase _ _ _ _ _ _ (proj1 Accepted)) (proj2 Accepted)) Restored)) as [Bank Scope].
    destruct Restored as [Paid _].
    assert (Pending : local_objects f <> [] -> SelectLocalPrefix.declarations (site_rest site) <> [] -> forall low z,
      fst (local_space w) <= low -> SelectLocalSpace.room (low,snd (local_space w)) (lc_mem l) z ->
      SelectLocalSpace.room (low,snd (local_space w)) t z).
    { intros Has _. destruct Image as (_ & _ & _ & _ & Laws & _). apply (FastRoom.pending c w _ _ Paid);
        [apply (proj1 (Laws i))|apply (proj2 (Laws i))]; exists f; auto. }
    assert (Delivered : SelectIndirectExit.returned_at F (rebind w childD) inner k y site o t true).
    { destruct Delivery as (fr & fuel & ir & K' & ro' & arrays' & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rest).
      now exists K',ro',arrays'. }
    destruct (Return y o t Accepted Paid Scope Bank Pending Delivered) as (next & Path & Run).
    exists next. split; [exact Path|]. rewrite <- Policy. apply as_tree in Run.
    eapply SelectRun.carry_path with (root:=next); [| | |exact Run|apply rt_refl].
    + auto.
    + intros last' pos z _ Here. now apply Inject.
    + auto.
Qed.
Lemma cross_with x sig j pair base l site pl rc s u start v p xs zs dest initial :
  let f := lf_fn (lc_frame l) in let args := site_args site in let n := site_name site in
  let symbol := SelectOutsideForm.target n sig in let pc := S p in
  let pop := import_pop args in let k := address_of a pc in
  let lines := (release pop ++ rfast_result rc Registers (channels_of dest))%list in
  let last := (pc + length lines)%nat in
  ImageRedirect.request x = Some (n,sig,site_result site,args) -> PacketChoice.route raw locate units relocate V providers library i x = true ->
  provider n = Some j -> fast_object (ImageViews.shared_world V) n = Some pair ->
  outside_name md n -> Abi.call_signature (site_result site) args = Some sig ->
  CallerCut.cut (extra:=extra) raw V providers i D how c l site xs ->
  (find_fn ge n = None -> external_target ge n = true -> is_free_name n = false ->
    ChosenCall.sent extra chosen raw V providers i how c site xs (lc_mem l)) ->
  BufferedOrigin.buffered c = true -> BufferedBase.current w md os a how ge (BufferedBase.support w md os a mode) [] c base initial start u ->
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
  run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo (cuts os md) (BufferedBase.either w md os a how E ge mode c) c (cuts os md p) l p v.
Proof.
  intros f args n symbol pc pop k lines last Request Test Own Object Outside Sig Caller Sent Adapter Now Actual Account Reach Replay
    Residents Alive Range Honest State Control Member Suffix Plan Ctx Framed Depth Home Res At Given Room Prepared Bound Line Label Open Tail Done Next.
  refine (cross_by_with (BufferedInvoke.indexed (how:=how) w md os a ge base E mode) _ x sig j pair base l site pl rc s u v p xs zs dest
    Request Test Own Object Outside Sig Caller Sent (SendCut.named_image_with raw V providers _ _ _ _ _ _ _ _ Gates)
    (FastOffer.named_clear_with raw locate units relocate V providers library provide marks root first Gates i l)
    _ _ Residents Alive Range Honest State Control Member Suffix Plan Ctx Framed Depth Home Res At Given Room Prepared Bound Line Label Open Tail Done Next).
  - intros last' pos z [Here Now']. split; [reflexivity|]. split; [exact Here|]. left. now exists base.
  - intros b inner Site Ret Params Amount Even.
    exact (BufferedSplitReturn.push_return (E:=E) Local w md os a ge mode c base l site b pl rc s u start v pc xs zs dest initial
      Adapter Now Actual Account Reach Replay Residents Alive (proj2 Range) Honest State Control Member Suffix Plan Ctx Framed Depth Home Res
      Site (mixed_values _ _ _ _ _ _ _ _ ge Given) Ret Params Given Amount Room Even Prepared Bound Tail Done Next).
Qed.
End Loaded.
Let route := JointInvariant.policy_by (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers root first evidence i D.
Definition cross_by DReturn DirectChild Pop Entry result os a mode Listing Policy inv rel x sig j pair base l site pl rc s u v p xs zs dest Request Test Own Object Outside Sig Caller :=
  @cross_by_with (LinkedIR.E_link_roots extra L) (fun _ _ _ _ _ _ h => h) (SendCut.ordinary_return (extra:=extra) raw V providers evidence Ordinary) None false route (fun _ _ _ _ _ ask => ask)
    DReturn DirectChild Pop Entry result os a mode Listing Policy inv rel x sig j pair base l site pl rc s u v p xs zs dest Request Test Own Object Outside Sig Caller (fun _ _ _ Bad => ltac:(discriminate Bad)).
Definition cross Gates DReturn DirectChild Pop Entry result Local os a mode Listing Policy x sig j pair base l site pl rc s u start v p xs zs dest initial Request Test Own Object Outside Sig Caller :=
  @cross_with (LinkedIR.E_link_roots extra L) (fun _ _ _ _ _ _ h => h) (SendCut.ordinary_return (extra:=extra) raw V providers evidence Ordinary) None false route (fun _ _ _ _ _ ask => ask)
    Gates DReturn DirectChild Pop Entry result Local os a mode Listing Policy x sig j pair base l site pl rc s u start v p xs zs dest initial Request Test Own Object Outside Sig Caller (fun _ _ _ Bad => ltac:(discriminate Bad)).
End Image.
End PrivateRoots.
Arguments cross_by {extra count arms} raw locate units relocate V providers i D c how library root first evidence Ordinary Linker Services DReturn DirectChild Pop Entry {result}.
Arguments cross {extra count arms} raw locate units relocate V providers i D c how library provide marks root first evidence Ordinary Linker Services Gates DReturn DirectChild Pop Entry {result}.
