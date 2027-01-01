(** The prepared caller must account for the entry read even if the
    helper stops. Only a return starts the copy, and that copy must
    use the reply delivered to this caller. *)
From Stdlib Require Import List ZArith Relations.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Amd64Word Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File
  Located SelectTerms SelectRep SelectFile SelectRouting SelectRuntime SelectImport ServiceRequest.
From Backend Require OpenIR SelectRun OpaqueSite OpaqueRoute OpaqueService SelectAdapterCall
  SelectLibrary ServiceReply.
Local Open Scope Z_scope.

(** The copy already has a proof using ordinary ownership. We keep
    every step of that proof and change only what the next cut records. *)
Lemma lift {rt lines} {a : addresses rt lines} (route : routing a) (E : OpenIR.effect)
    owned result ge lo cut before after c stop l pc u :
  (forall f m v p n r, FileCall.owned f m v p n r -> owned f m v p n r) ->
  (forall z j v, before c z j v -> after c z j v) ->
  run_by route (OutsideStep:=E) FileCall.owned result ge lo cut before c stop l pc u ->
  run_by route (OutsideStep:=E) owned result ge lo cut after c stop l pc u.
Proof.
  intros More End. rewrite !as_tree.
  assert (Allow : forall z v line, permitted FileCall.owned a lo c z v line -> permitted owned a lo c z v line).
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

Theorem dispatch (route : routing a) (E : OpenIR.effect) result lo cut ir tag sig
    (prepared : machine -> Prop) (post : OpaqueService.event -> function_call -> lconfig -> nat -> machine -> Prop) :
  let owned := fun f m v p n r => FileCall.owned f m v p n r \/
    (f = c /\ m = lc_mem l /\ prepared v /\ OpaqueSite.request_read ge lo l ir q v p n r) in
  OpaqueSite.early lo l ir -> at_lower ge ir q -> evaluated ge ir q ->
  ServiceReply.selected a q b u tag sig -> sig <> Abi.never_signature ->
  8 <= stack u <= stack (call_machine c) -> limit (call_machine c) - stack_slack <= stack u - 8 ->
  prepared u -> stays route SelectAdapterCall.generic_line u -> contract ->
  (exists F thread D, offered_indirect w md a c s inner pc F false /\ registered_generic w thread inner F D /\
    forall o m e v, call_helper rt (symbol_name b) u = Some v ->
    OpaqueService.returns extra svc ge ir (reply q o m) e ->
    (m_regions m = m_regions (lc_mem l) \/ exists ptr, free_res ptr (lc_mem l) = Some (ok,m)) ->
    SelectLibrary.library_delivery F (rebind w D) inner k v s o m ->
    run_by route (OutsideStep:=E) FileCall.owned result ge lo cut (post (reply q o m)) c (cut (S pc)) l (S pc) v) ->
  run_by route (OutsideStep:=E) owned result ge lo cut
    (fun f z j v => exists o m e, OpaqueService.returns extra svc ge ir (reply q o m) e /\ post (reply q o m) f z j v)
    c false l pc u.
Proof.
  intros owned Early Lower Args Chosen Fast Range Low Prep Stay Rule (F & thread & D & Offer & Registered & Next).
  pose proof Chosen as (Bounds & Base & Sig & Tag & Miss & Slot).
  destruct (OpaqueSite.selected_request a ge ir q c lo l u sig tag (symbol_name b)
    Early Lower Sig Fast Bounds Tag Slot Base Range Low) as [Access Step].
  unfold OpaqueRoute.call_line in Access,Step. apply Z.eqb_neq in Miss. rewrite Miss in Access,Step.
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 Offer))))) as Line.
  eapply routed_line; [exact Line|exact Stay| |].
  - destruct Access as (op & Decode & P). exists op. split; [exact Decode|]. intros p n r T.
    destruct (P p n r T) as [[Own|Read]|Rest]; [left; now left| |now right].
    left. right. split; [reflexivity|]. split; [reflexivity|now split].
  - intro h. rewrite Step. unfold contract in Rule. unfold helper_result.
    destruct (call_helper rt (symbol_name b) u) as [v|] eqn:Called.
    + destruct (ServiceReply.success extra svc w md a ge c l q b pc u lo ir tag sig F thread D v
        Early Lower Args Chosen Offer Registered Rule Called) as (_ & o & m & e & Return & Op & Delivery).
      exists l. split; [apply rt_refl|].
      eapply lift; [intros; now left| |exact (Next o m e v eq_refl Return Op Delivery)].
      intros z j t Tail. exists o,m,e. now split.
    + destruct Rule as (reason & Stop & Ok). unfold without_return,runtime_stop. rewrite Stop. now left.
Qed.
End Call.
