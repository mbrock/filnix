(** The helper chooses one reply for the prepared caller. The IR may
    allow several outcomes, but the machine must deliver the one we
    use to resume the caller, in the same output memory. *)
From Stdlib Require Import List ZArith Bool.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Amd64Word Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File
  Located SelectTerms SelectRuntime SelectImport ServiceRequest.
From Backend Require OpenIR OpaqueService OpaqueRoute OpaqueSite SelectLibrary SelectAdapterCall LocatedTyped.
Local Open Scope Z_scope.

Section Reply.
Context (extra : list Values.ptr) (svc : OpaqueService.service) (w : world) (md : Syntax.module)
  {rt lines} (a : addresses rt lines) (ge : genv) (c : function_call) (l : lconfig)
  (q : request) (b : binding) (pc : nat) (u : machine).
Let k := address_of a (S pc).
Let inner := invoke b (actual q) (lc_mem l) u k.
Let s := continuation l q.

Definition selected tag sig :=
  16 <= base q < 2^48 /\ get_reg S64 RSI u = base q /\
  Abi.call_signature (dest q) (args q) = Some sig /\ OpaqueRoute.tagged u (base q) tag /\ tag <> sig /\
  OpaqueRoute.service a u (base q) tag sig (symbol_name b).

(** The contract applies only to a successful call. The caller supplies
    the frame and its registration before the helper supplies any words. *)
Definition contract := forall tag sig F thread D v,
  In (base q) (ge_opaque ge) -> selected tag sig ->
  offered_indirect w md a c s inner pc F false -> registered_generic w thread inner F D ->
  call_helper rt (symbol_name b) u = Some v ->
  exists o m, svc ge (base q) (dest q) (args q) (actual q) (lc_mem l) o m /\
    OpenIR.E_roots extra ge s (actual q) (lc_mem l) o m /\
    (m_regions m = m_regions (lc_mem l) \/ exists p, free_res p (lc_mem l) = Some (ok,m)) /\
    SelectLibrary.library_delivery F (rebind w D) inner k v s o m.

Theorem success lo ir tag sig F thread D v :
  OpaqueSite.early lo l ir -> at_lower ge ir q -> evaluated ge ir q -> selected tag sig ->
  offered_indirect w md a c s inner pc F false -> registered_generic w thread inner F D ->
  contract -> call_helper rt (symbol_name b) u = Some v ->
  (forall h, file_step a h pc SelectAdapterCall.generic_line u = Some (Go (S pc),v)) /\
  exists o m e, OpaqueService.returns extra svc ge ir (reply q o m) e /\
    (m_regions m = m_regions (lc_mem l) \/ exists p, free_res p (lc_mem l) = Some (ok,m)) /\
    SelectLibrary.library_delivery F (rebind w D) inner k v s o m.
Proof.
  intros Early Lower Args Chosen Offer Registered Rule Called.
  split.
  - destruct Chosen as (Range & Base & _ & _ & Miss & Slot).
    destruct (OpaqueRoute.transfer a u _ _ _ _ Range Base Slot) as (op & _ & _ & Step).
    unfold OpaqueRoute.call_line in Step. apply Z.eqb_neq in Miss. rewrite Miss in Step.
    intro h. rewrite Step. unfold helper_result. now rewrite Called.
  - destruct (Rule tag sig F thread D v (registered_lower _ _ _ Lower) Chosen Offer Registered Called)
      as (o & m & Service & Effect & Op & Delivery).
    exists o,m. assert (Bind : exists e, returned_env (dest q) o (fr_env (c_frame ir)) = Some e).
    { destruct Effect as (born & extended & src & wr & rel & ys & _ & _ & _ & _ & _ & Packet & _).
      destruct Delivery as (K & ro & arrays & _ & _ & _ & _ & (body & _ & x & lw & cap & _ & _ & _ & Result) & _).
      change (OpenIR.result_packet (dest q) o ys) in Packet.
      unfold s,continuation in Result. cbn [site_result] in Result.
      destruct (dest q) as [|d cls|ds]; try contradiction; subst o.
      - eexists; reflexivity.
      - cbn [returned_env]. rewrite (LocatedTyped.canonical_at_class _ _ (proj1 (proj2 Packet))). eexists; reflexivity. }
    destruct Bind as [e Bind]. exists e. split; [|now split].
    split; [exact Lower|]. split; [exact Args|]. destruct Early as (st & _ & ->). split; [exact Service|].
    split; [exact (proj2 (OpaqueService.same_bound extra ge s _ _ _ _) Effect)|exact Bind].
Qed.

(** The setup proof chooses the frame first. Its continuation receives
    the event obtained from the actual machine return, including the
    precise memory in which the helper delivered the result. *)
Theorem resume lo ir tag sig v (post : OpaqueService.event -> machine -> Prop) :
  OpaqueSite.early lo l ir -> at_lower ge ir q -> evaluated ge ir q -> selected tag sig ->
  contract -> call_helper rt (symbol_name b) u = Some v ->
  (exists F thread D, offered_indirect w md a c s inner pc F false /\ registered_generic w thread inner F D /\
    forall o m e t, call_helper rt (symbol_name b) u = Some t ->
      OpaqueService.returns extra svc ge ir (reply q o m) e ->
      (m_regions m = m_regions (lc_mem l) \/ exists p, free_res p (lc_mem l) = Some (ok,m)) ->
      SelectLibrary.library_delivery F (rebind w D) inner k t s o m -> post (reply q o m) t) ->
  (forall h, file_step a h pc SelectAdapterCall.generic_line u = Some (Go (S pc),v)) /\
  exists o m e, OpaqueService.returns extra svc ge ir (reply q o m) e /\ post (reply q o m) v.
Proof.
  intros Early Lower Args Chosen Rule Called (F & thread & D & Offer & Registered & Next).
  destruct (success lo ir tag sig F thread D v Early Lower Args Chosen Offer Registered Rule Called)
    as (Step & o & m & e & Return & Op & Delivery).
  split; [exact Step|]. exists o,m,e. split; [exact Return|exact (Next o m e v Called Return Op Delivery)].
Qed.
End Reply.

(** A refusal can stop, escape or have no step. None of these outcomes
    returns control to the next instruction. *)
Lemma no_return rt key u pc v : call_helper rt key u = None ->
  helper_result rt pc key u <> Some (Go (S pc),v).
Proof.
  intro H. unfold helper_result. rewrite H. unfold without_return,runtime_stop.
  destruct (helper_stop rt key u); [discriminate|]. destruct (helper_resume rt key u); discriminate.
Qed.
