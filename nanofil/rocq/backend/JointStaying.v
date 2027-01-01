(** An indirect call can reach a library routine without entering
    another compiled file. The address in the function object tells
    us which runtime contract applies and whether the caller resumes. *)
From Stdlib Require Import List String ZArith Lia Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Machine Amd64Memory Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File
  Gimso SelectTerms SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews ImageExtended SelectDriver.
From Backend Require BufferedOrigin DirectManifest NextChoice SelectFile Joint SelectIndirectLink
  LibraryChoice LibraryGeneric LibraryMixed DeliveryDesign SelectLibrary ImageRedirect LibraryOffer ImagePolicy PacketChoice.
From Backend Require JointInvariant SelectSignatures JointFamilies.
Import ListNotations.
Local Open Scope Z_scope.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Rows.
Context {count:nat}.
Context {pointer : JointInvariant.test count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable below : id -> bool.
Variable start : id.
Variable first : function_call.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Section Call.
Variable i : id.
Variable D : footprint.
Variable how : BufferedOrigin.binding.
Let A := files i.
Let w := active_world V i D.

(** Both call sequences load a destination from memory. Once we know
    that the address lies outside the image, the machine either takes
    the runtime's answer or stops with the reported exception. *)
Lemma run p l u key (accept:machine -> Prop) a x dst :
  file_decode (code A) l = Some (Extra (Indirect a)) -> outside_call files locate relocate i l = None ->
  effective_address a u = x -> accessible S64 x u = true -> word_at u x = dst ->
  locate dst = None -> external_at (addr A) dst = Some key -> entry_for (addr A) dst key ->
  (match call_helper (rt A) key u with Some v => accept v | None =>
    exists why, helper_stop (rt A) key u = Some why /\ SelectFile.runtime_exception (RuntimeStop key why) u end) ->
  SelectSignatures.local_step (extra:=extra) pointer raw locate units relocate V providers start first Linked Services i D how p l u key accept.
Proof.
  intros Decode Outside Addr Read Word Away Ext (Line & other & At & Report & Ne & _) Answer.
  rewrite Ext in At. injection At as <-.
  assert (No : foreign files locate relocate i l u = None).
  { unfold foreign,FunctionImage.destination. fold A. rewrite Decode,Addr,Read,Word.
    unfold FunctionImage.lookup. fold A. now rewrite Line,Away. }
  split; [exact No|]. split; [exact Outside|]. split.
  - change (ImagePolicy.leaves files locate relocate i l u = false). unfold ImagePolicy.leaves. now rewrite No,Outside.
  - intro h. cbv zeta. fold files A. unfold word_at in Word. rewrite (indirect_external (addr A) h p l a u key Decode
      ltac:(now rewrite Addr) ltac:(now rewrite Addr,Word) ltac:(now rewrite Addr,Word)),Report.
    apply String.eqb_neq in Ne. rewrite Ne. unfold helper_result. destruct (call_helper (rt A) key u) as [v|].
    + left. now exists v.
    + destruct Answer as (why & Stop & Good). right. exists why. unfold without_return,runtime_stop. now rewrite Stop.
Qed.
Variable c : function_call.

(** Both library calls require a numeric signature. The packet decoder
    must therefore return the same number, not a long signature. *)
Local Lemma numeric_packet x n sig d args :
  ImageRedirect.request x = Some (n,sig,d,args) ->
  PacketChoice.packet_request x = Some (n,Plan.SigNumber sig,d,args).
Proof.
  rewrite PacketChoice.numeric.
  destruct (PacketChoice.packet_request x) as [[[[key [|]] dst] xs]|]; intro Req; inversion Req; reflexivity.
Qed.

(** The thunk calls through the first word of the function object.
    The library registration identifies the routine at that address. *)
Lemma thunk : SelectSignatures.Thunk (extra:=extra) pointer raw locate units relocate V providers library below start first Linked Services i D c how.
Proof.
  intros x site b xs m p u F thread d k inner (Route & Grant & sig & Req) Entry Reg Read (r & Spec & Word).
  unfold Joint.grant_roots in Grant. cbn zeta in Grant. rewrite Route,Req in Grant.
  specialize (Grant site b xs m k u F thread d Entry Reg).
  unfold Joint.choose_route in Route. cbn zeta in Route. rewrite Req,(numeric_packet _ _ _ _ _ Req) in Route.
  do 3 (match type of Route with (if ?test then _ else _) = _ => destruct test eqn:?; try discriminate end).
  2: { destruct (Redirect.extra raw locate relocate V providers library i x); discriminate. }
  destruct (DirectManifest.owner providers (site_name site)) eqn:Owner; [match type of Route with (if ?t then _ else _) = _ => destruct t; discriminate end|].
  destruct (LibraryMixed.runtime raw V providers locate relocate library i (site_name site) sig (site_result site) (site_args site)) eqn:Check; [|discriminate].
  destruct (LibraryMixed.checked_runtime raw units V providers locate relocate library i _ _ _ _ Owner Check)
    as (r' & Spec' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Away & _ & _ & Ext & Link & _).
  rewrite Spec in Spec'. injection Spec' as <-.
  destruct Entry as [(r' & Name & _ & Key & _) _]. unfold LibraryChoice.named in Name.
  rewrite term_eqb_refl,Spec in Name. injection Name as <-.
  eapply run with (a:=mkAddress RSI 0) (x:=get_reg S64 RSI u) (dst:=LibraryMixed.destination r);
    [reflexivity|reflexivity| |exact Read|exact Word|exact Away|rewrite Key; exact Ext|rewrite Key; exact Link|exact Grant].
  change (wrap S64 (get_reg S64 RSI u + 0) = get_reg S64 RSI u). rewrite Z.add_0_r. apply wrap_small,get_reg_range.
Qed.
(** The generic call reads the second word. A caller that received a
    packet must use the contract for the arguments it actually received. *)
Lemma generic : SelectSignatures.Generic (extra:=extra) pointer raw locate units relocate V providers library below start first Linked Services i D c how.
Proof.
  intros x site b xs m p u F thread d r obj key k inner (Route & Grant & sig & Req) Tied Spec Pin Ext Ask.
  unfold Joint.grant_roots in Grant. cbn zeta in Grant. rewrite Route,Req in Grant.
  assert (Response : generic_header w obj (LibraryMixed.destination r) /\
    SelectLibrary.library_answer w (addr A) (env A) (OpenIR.E_roots extra) site b xs m p u F d).
  { destruct (BufferedOrigin.buffered c) eqn:Buf.
    - destruct (Grant r obj key Spec Pin Ext) as [Header Law]. split; [exact Header|].
      exact (Law _ _ _ _ _ _ _ _ _ Ask).
    - destruct (Grant r obj key Spec Pin Ext) as [Header Law]. split; [exact Header|].
      destruct how.
      + apply BufferedOrigin.generic_ask_fixed in Ask; [exact (Law _ _ _ _ _ _ _ _ _ Ask)|exact Buf].
      + destruct Tied as [B _]. unfold BufferedOrigin.buffered in Buf. rewrite B,orb_true_r in Buf. discriminate. }
  destruct Response as [[Max Header] Answer].
  destruct Ask as (Row & Fast & _ & Base & Mem & Read & Line & _).
  unfold LibraryGeneric.only in Row. rewrite term_eqb_refl in Row. injection Row as <-.
  rewrite Pin in Base. injection Base as Base. subst obj.
  destruct (Header u m Mem) as (_ & _ & _ & Word).
  pose proof (numeric_packet _ _ _ _ _ Req) as Packet.
  unfold Joint.choose_route in Route. cbn zeta in Route. rewrite Req,Packet in Route.
  do 2 (match type of Route with (if ?test then _ else _) = _ => destruct test; try discriminate end).
  match type of Route with (if ?test then _ else _) = _ => destruct test eqn:Pass end.
  2: { destruct (Redirect.extra raw locate relocate V providers library i x); discriminate. }
  destruct (DirectManifest.owner providers (site_name site)) eqn:Owner; [match type of Route with (if ?t then _ else _) = _ => destruct t; discriminate end|].
  destruct (LibraryMixed.runtime raw V providers locate relocate library i (site_name site) sig (site_result site) (site_args site)) eqn:Check; [discriminate|].
  unfold PacketChoice.route,LibraryChoice.check in Pass. rewrite Packet,Req,Owner,Check in Pass.
  change (LibraryGeneric.check raw locate relocate V providers library i (site_name site) sig (site_result site) (site_args site) = true) in Pass.
  unfold LibraryGeneric.check in Pass. rewrite Owner,Spec in Pass.
  change (fast_object (at_file V i) (site_name site) = None) in Fast.
  change (function_lower (at_file V i) (site_name site) = Some (get_reg S64 RSI u)) in Pin.
  rewrite Fast,Pin in Pass.
  do 2 (match type of Pass with context[match ?v with Some _ => _ | None => _ end] => destruct v; try discriminate end).
  destruct (locate (LibraryMixed.destination r)) eqn:Away; [discriminate|].
  change (external_at (addr (DirectManifest.image raw V providers i)) (LibraryMixed.destination r) = Some key) in Ext.
  rewrite Ext in Pass. destruct (reporter_reason key) eqn:Report;
    repeat match type of Pass with context[match ?v with Some _ => _ | None => _ end] => destruct v; try discriminate end.
  rewrite !andb_true_iff in Pass.
  assert (Ne : key <> "filc_optimized_access_check_fail"%string) by (apply String.eqb_neq,negb_true_iff; tauto).
  eapply run with (a:=mkAddress RSI 8) (x:=get_reg S64 RSI u+8) (dst:=LibraryMixed.destination r);
    [reflexivity|reflexivity| |exact Read|exact Word|exact Away|exact Ext| |exact Answer].
  - unfold effective_address. cbn [address_base address_displacement].
    apply wrap_small. pose proof (get_reg_range S64 RSI u). lia.
  - split; [|exists key; repeat split; assumption]. unfold SelectLibrary.target in Line.
    now rewrite <- Word.
Qed.
End Call.

Theorem Thunk : JointFamilies.Thunk (extra:=extra) raw locate units relocate V providers library below start first Linked Services pointer.
Proof. intros i D c how. exact (thunk i D how c). Qed.
Theorem Generic : JointFamilies.Generic (extra:=extra) raw locate units relocate V providers library below start first Linked Services pointer.
Proof. intros i D c how. exact (generic i D how c). Qed.
End Rows.
End PrivateRoots.
