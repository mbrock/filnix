(** The prepared caller must account for the entry read even if the
    helper stops. Only a return starts the copy, and that copy must
    use the reply delivered to this caller. *)
From Stdlib Require Import List ZArith Relations Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Amd64Word Amd64Machine Amd64Step Amd64Flow Amd64ProcedureLoop Amd64File
  Located SelectTerms SelectRep SelectFile SelectRouting SelectRuntime SelectImport ServiceRequest.
From Backend Require OpenIR SelectRun OpaqueSite OpaqueRoute OpaqueService SelectAdapterCall
  SelectLibrary ServiceReply SelectCrossEdge FunctionImage ImagePolicy UniqueCheck OpaqueLoader OutsideEntry ServiceSetup.
Local Open Scope Z_scope.

(** The loader checks the initial entry, but the processor reads the
    live one. Both entries must resolve to the same address if they
    resolve to the same helper key. *)
Definition routed {rt lines} (a : addresses rt lines) (leaves : Asm.line -> machine -> bool) key :=
  forall u, external_at a (word_at u (effective_address (mkAddress RSI 8) u)) = Some key ->
    leaves SelectAdapterCall.generic_line u = false.

Lemma linked {count} (files : Fin.t count -> SelectCrossEdge.file) locate relocate i initial expected bs lower key :
  OpaqueLoader.check files locate i initial expected bs = true -> In lower bs -> expected lower 8 = Some key ->
  routed (SelectCrossEdge.addr (files i)) (ImagePolicy.leaves files locate relocate i) key.
Proof.
  intros Check Member Key u Live.
  pose proof (proj1 (forallb_forall _ _) Check lower Member) as Row.
  unfold OpaqueLoader.row in Row. rewrite !andb_true_iff in Row. destruct Row as [[_ Slot] _].
  unfold OpaqueLoader.slot in Slot. rewrite Key,andb_true_iff in Slot.
  destruct (OutsideEntry.sound _ _ _ _ _ (proj2 Slot)) as [Away [Local [Entry _]]].
  unfold FunctionImage.lookup in Away. rewrite Local in Away.
  pose proof (proj1 (external_linked _ _ _ _ _ Entry)) as Old.
  pose proof (proj1 (external_linked _ _ _ _ _ Live)) as Now.
  unfold ImagePolicy.leaves. destruct (FunctionImage.foreign _ _ _ _ _ _) as [[j p]|] eqn:Foreign; [|reflexivity].
  destruct (UniqueCheck.named_or_indirect files locate relocate i _ _ _ _ Foreign)
    as [(d & Dec & Hit)|(name & x & Call & _)]; [|discriminate].
  change (Some (Extra (Indirect (mkAddress RSI 8))) = Some (Extra (Indirect d))) in Dec.
  injection Dec as <-. congruence.
Qed.

Lemma stays_selected {rt lines} (a : addresses rt lines) (route : routing a) q b u tag sig :
  routed a (SelectRun.leaves (policy_of route)) (symbol_name b) -> ServiceReply.selected a q b u tag sig ->
  stays route SelectAdapterCall.generic_line u.
Proof.
  intros Route (Range & Base & _ & _ & Miss & _ & _ & Entry & _). apply Route.
  unfold OpaqueRoute.offset in Entry. apply Z.eqb_neq in Miss. rewrite Miss in Entry.
  unfold effective_address. cbn [address_base address_displacement]. rewrite Base,wrap_small; [exact Entry|].
  change (0 <= base q + 8 < 2^64). lia.
Qed.

(** The copy already has a proof using ordinary ownership. We keep
    every step of that proof and change only what the next cut records. *)
Lemma lift {rt lines} {a : addresses rt lines} (route : routing a) (E : OpenIR.effect)
    (source : function_call -> Memory.mem -> machine -> Z -> Z -> rights -> Prop)
    owned result ge lo cut before after c stop l pc u :
  (forall f m v p n r, source f m v p n r -> owned f m v p n r) ->
  (forall z j v, before c z j v -> after c z j v) ->
  run_by route (OutsideStep:=E) source result ge lo cut before c stop l pc u ->
  run_by route (OutsideStep:=E) owned result ge lo cut after c stop l pc u.
Proof.
  intros More End. rewrite !as_tree.
  assert (Allow : forall z v line, permitted source a lo c z v line -> permitted owned a lo c z v line).
  { intros z v line (o & D & P). exists o. split; [exact D|]. intros p n r T.
    destruct (P p n r T) as [Own|Rest]; [left; now apply More|now right]. }
  revert stop l pc u. fix IH 5. intros stop l pc u Run.
  destruct Run as [l pc u State|l next pc u n At Steps Tail|l pc u op suf args x At Permit Stay Next Halt Progress|
    l pc u op suf args accept x At Permit Away Ask Resume].
  - apply SelectRun.leaf. now apply End.
  - eapply SelectRun.label_step; [exact At|exact Steps|exact (IH _ _ _ _ Tail)].
  - eapply SelectRun.local_step; [exact At| |exact Stay| |exact Halt|exact Progress].
    + destruct Permit as [P|(last & Step & o & D & P)].
      * left. now apply Allow.
      * right. exists last. split; [exact Step|]. exists o. split; [exact D|]. intros p n r T.
        destruct (P p n r T) as [Own|Rest]; [left; now apply More|now right].
    + intros h j v Choice Step. destruct (Next h j v Choice Step) as (m & Steps & Tail).
      exists m. split; [exact Steps|exact (IH _ _ _ _ Tail)].
  - eapply SelectRun.transfer; [exact At|now apply Allow|exact Away|exact Ask|].
    intros v Accept Prefix. destruct (Resume v Accept Prefix) as (m & Steps & Tail).
    exists m. split; [exact Steps|exact (IH _ _ _ _ Tail)].
Qed.

(** The enclosing guard also pays for the tag. It preserves the line
    on each permission and changes the claim at the end of the copy. *)
Lemma widen {rt lines} {a : addresses rt lines} (route : routing a) E source owned result ge lo cut before after c stop l pc u :
  (forall j f m v p n r, source j f m v p n r -> owned j f m v p n r) ->
  (forall z j v, before c z j v -> after c z j v) ->
  ServiceSetup.dispatch route E source result ge lo cut before c stop l pc u ->
  ServiceSetup.dispatch route E owned result ge lo cut after c stop l pc u.
Proof.
  intros More End Run part Line Copy. apply Run.
  - intros z j v op suf args At Stay (o & Decode & Permit) Steps.
    refine (Line _ _ _ _ _ _ At Stay _ Steps). exists o. split; [exact Decode|].
    intros p n r Hit. destruct (Permit p n r Hit) as [Own|Rest]; [left; now apply More|now right].
  - intros s z j v Tail. apply Copy. eapply lift; [|exact End|exact Tail]. auto.
Qed.

Lemma forget {rt lines} {a : addresses rt lines} (route : routing a) E source owned result ge lo cut after c stop l pc u :
  (forall j f m v p n r, source j f m v p n r -> owned f m v p n r) ->
  (forall f m v p n r, FileCall.owned f m v p n r -> owned f m v p n r) ->
  ServiceSetup.dispatch route E source result ge lo cut after c stop l pc u ->
  run_by route (OutsideStep:=E) owned result ge lo cut after c stop l pc u.
Proof.
  intros More Old Run. apply Run.
  - intros z j v op suf args At Stay (o & Decode & Permit) Steps.
    eapply routed_line; [exact At|exact Stay| |exact Steps]. exists o. split; [exact Decode|].
    intros p n r Hit. destruct (Permit p n r Hit) as [Own|Rest]; [left; exact (More j _ _ _ _ _ _ Own)|now right].
  - intros s z j v Tail. eapply lift; [exact Old| |exact Tail]. auto.
Qed.

Section Call.
Context (extra : list Values.ptr) (svc : OpaqueService.service) (w : world) (md : Syntax.module)
  {rt lines} (a : addresses rt lines) (ge : genv) (c : function_call) (l : lconfig)
  (q : request) (b : binding) (pc : nat) (u : machine).
Let k := address_of a (S pc).
Let inner := invoke b (actual q) (lc_mem l) u k.
Let s := continuation l q.

(** A missing return does not justify a stop. The runtime must report
    a reason that the machine accepts in this state. *)
Definition contract :=
  match call_helper rt (symbol_name b) u with
  | Some _ => ServiceReply.contract extra svc w md a ge c l q b pc u
  | None => exists reason, helper_stop rt (symbol_name b) u = Some reason /\
      runtime_exception (RuntimeStop (symbol_name b) reason) u
  end.

(** The helper must have delivered this outcome and memory to the
    offered frame. A second permitted outcome cannot replace them. *)
Definition receipt before o m := let child := invoke b (actual q) (lc_mem l) before k in
  exists F thread D v, offered_indirect w md a c s child pc F false /\ registered_generic w thread child F D /\
  call_helper rt (symbol_name b) before = Some v /\
  (forall h, file_step a h pc SelectAdapterCall.generic_line before = Some (Go (S pc),v)) /\
  SelectLibrary.library_delivery F (rebind w D) child k v s o m.

Theorem dispatch (route : routing a) (E : OpenIR.effect) result lo cut ir tag sig
    (prepared : machine -> Prop) (post : OpaqueService.event -> function_call -> lconfig -> nat -> machine -> Prop) :
  let owned := fun j f m v p n r => FileCall.owned f m v p n r \/
    (j = pc /\ f = c /\ m = lc_mem l /\ prepared v /\ OpaqueSite.request_read ge lo l ir q v p n r) in
  OpaqueSite.early lo l ir -> at_lower ge ir q -> evaluated ge ir q ->
  ServiceReply.selected a q b u tag sig -> sig <> Abi.never_signature ->
  8 <= stack u <= stack (call_machine c) -> limit (call_machine c) - stack_slack <= stack u - 8 ->
  prepared u -> stays route SelectAdapterCall.generic_line u ->
  (forall F thread D, offered_indirect w md a c s inner pc F false -> registered_generic w thread inner F D -> contract) ->
  (exists F thread D, offered_indirect w md a c s inner pc F false /\ registered_generic w thread inner F D /\
    forall o m e v, call_helper rt (symbol_name b) u = Some v ->
    OpaqueService.returns extra svc ge ir (reply q o m) e ->
    (m_regions m = m_regions (lc_mem l) \/ exists ptr, free_res ptr (lc_mem l) = Some (ok,m)) ->
    SelectLibrary.library_delivery F (rebind w D) inner k v s o m ->
    run_by route (OutsideStep:=E) FileCall.owned result ge lo cut (post (reply q o m)) c (cut (S pc)) l (S pc) v) ->
  ServiceSetup.dispatch route E owned result ge lo cut
    (fun f z j v => exists o m e, OpaqueService.returns extra svc ge ir (reply q o m) e /\
      (exists before, prepared before /\ receipt before o m) /\ post (reply q o m) f z j v)
    c false l pc u.
Proof.
  intros owned Early Lower Args Chosen Fast Range Low Prep Stay Rule (F & thread & D & Offer & Registered & Next).
  specialize (Rule F thread D Offer Registered).
  pose proof Chosen as (Bounds & Base & Sig & Tag & Miss & Slot).
  destruct (OpaqueSite.selected_request a ge ir q c lo l u sig tag (symbol_name b)
    Early Lower Sig Fast Bounds Tag Slot Base Range Low) as [Access Step].
  unfold OpaqueRoute.call_line in Access,Step. apply Z.eqb_neq in Miss. rewrite Miss in Access,Step.
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 Offer))))) as Line.
  eapply ServiceSetup.line; [exact Line|exact Stay| |].
  - destruct Access as (op & Decode & P). exists op. split; [exact Decode|]. intros p n r T.
    destruct (P p n r T) as [[Own|Read]|Rest]; [left; now left| |now right].
    left. right. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|now split].
  - intro h. rewrite Step. unfold contract in Rule. unfold helper_result.
    destruct (call_helper rt (symbol_name b) u) as [v|] eqn:Called.
    + destruct (ServiceReply.success extra svc w md a ge c l q b pc u lo ir tag sig F thread D v
        Early Lower Args Chosen Offer Registered Rule Called) as (Go & o & m & e & Return & Op & Delivery).
      exists l. split; [apply rt_refl|].
      intros run RuleLine Copy. apply Copy.
      eapply lift with (source:=FileCall.owned); [auto| |exact (Next o m e v eq_refl Return Op Delivery)].
      intros z j t Tail. exists o,m,e. split; [exact Return|]. split; [|exact Tail].
      exists u. split; [exact Prep|]. exists F,thread,D,v. split; [exact Offer|]. split; [exact Registered|].
      split; [exact Called|now split].
    + destruct Rule as (reason & Stop & Ok). unfold without_return,runtime_stop. rewrite Stop. now left.
Qed.
End Call.
