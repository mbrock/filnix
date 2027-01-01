(** A caller needs the memory that the callee actually delivered after
    cleanup. A nested service may have changed that memory. The caller
    can hide the sequence of services, but must still recover its own
    reservation from the callee's allocation account. *)
From Stdlib Require Import List ZArith.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Amd64Word SelectTerms OpenIR LinkedIR ServiceLink.
From Backend Require ServiceRows LinkedRows LinkedExact LocatedMemory SelectPacket
  SelectContext SelectFileExit SelectFramedSafety History Ledger ReturnRefund ExitHistory.
Import ListNotations.
Local Open Scope Z_scope.

(** The exit packet already proves that a word returned at width W fits
    in 32 bits. Reading its low half in the caller leaves it unchanged. *)
Lemma delivered r o ys : result_packet r o ys -> delivery r None o = Some o.
Proof.
  destruct r as [|d k|ds],o; try contradiction; try reflexivity.
  destruct k,x; try reflexivity. intros [_ [Range _]].
  cbn [delivery observed]. unfold wrap. rewrite Z.mod_small by exact Range. reflexivity.
Qed.

Section Boundary.
Variable extra : list Values.ptr.
Variable svc : OpaqueService.service.
Variable L : LinkedIR.links.
Local Abbreviation R := (ServiceLink.linked extra svc L).
Definition effect := forget R.
Definition runs ge c d := exists log, path extra svc R ge log c d.

Theorem E_link_boundary_roots ge s xs m o t : LinkedRows.environments L -> effect ge s xs m o t ->
  LocatedMemory.canonical_memory m -> freed_empty (m_regions m) -> objects_fit (m_regions t) ->
  (exists ys, result_packet (site_result s) o ys) -> boundary s m o t.
Proof.
  intros Env [log Eff]. exact (ServiceRows.linked_boundary extra svc L log _ _ _ _ _ _ Env Eff).
Qed.

(** Both receipt proofs have these facts after they unpack the delivery.
    The path ends before cleanup. The output memory belongs to the same
    return, after the callee has invalidated its locals. *)
Lemma exact_return src dst f s xs m o t tag fr fuel ir :
  L src (site_name s) = Some (dst,f) -> fn_name f = site_name s ->
  find_fn dst (site_name s) = Some (Defined f) -> fn_ret f = Abi.result_ret (site_result s) ->
  map fst (fn_params f) = map SelectPacket.arg_class (site_args s) ->
  Abi.call_signature (site_result s) (site_args s) = Some tag ->
  Forall2 (fun p x => word_at_class (fst p) x = Some x) (fn_params f) xs ->
  call_frame f xs = Some fr -> fuel < 0 -> runs dst (mkConfig fr [] m fuel) ir ->
  c_callers ir = [] -> final dst ir o -> invalidate_locals (fr_locals (c_frame ir)) (c_mem ir) = Some t ->
  (exists ys, result_packet (site_result s) o ys) -> effect src s xs m o t.
Proof.
  intros Link Name Found Sig Params Code Args Frame Neg [log Path] Stack Final Clean [ys Packet].
  exists log. refine (ServiceLink.compiled_return extra svc L log _ _ _ _ _ _ _ _ Link Name Found _).
  exists xs,None,fr,fuel,ir,o. split; [exact (LinkedExact.exact_conv _ _ _ _ Sig Params Code Args)|].
  split; [exact Frame|]. split; [exact Neg|]. split; [exact Path|]. split; [exact Stack|].
  split; [exact Final|]. split; [exact Clean|exact (delivered _ _ _ Packet)].
Qed.

(** The receipt does not assume that a memory boundary pays for the
    caller's stack. The ledger accounts for the run up to the last
    instruction, and the final pop releases the remaining locals. *)
Theorem receipt src dst s child tag F w scan context world j v o t last ls :
  LinkedRows.environments L -> L src (site_name s) = Some (dst,call_function child) ->
  fn_name (call_function child) = site_name s -> find_fn dst (site_name s) = Some (Defined (call_function child)) ->
  fn_ret (call_function child) = Abi.result_ret (site_result s) ->
  map fst (fn_params (call_function child)) = map SelectPacket.arg_class (site_args s) ->
  Abi.call_signature (site_result s) (site_args s) = Some tag ->
  SelectContext.entered F w child ->
  SelectFramedSafety.delivery runs scan context world dst child j v o t ->
  objects_fit (m_regions t) -> SelectFileExit.packet (fn_ret (call_function child)) o ->
  Ledger.account w (call_memory child) last -> invalidate_locals ls last = Some t ->
  accepted effect src s (call_arguments child) (call_memory child) o t /\ History.paid w (call_memory child) t.
Proof.
  intros Env Link Name Found Sig Params Code Enter Given Fit Typed Account Pop.
  destruct Enter as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bytes & _ & Empty & Args & _).
  destruct Given as (fr & fuel & ir & K & ro & arr & Frame & Neg & Path & Stack & Final & _ & Clean & _).
  pose proof (Typed _ Sig) as Packet.
  pose proof (exact_return _ _ _ _ _ _ _ _ _ _ _ _ Link Name Found Sig Params Code Args Frame Neg Path Stack Final Clean Packet) as Eff.
  pose proof (E_link_boundary_roots _ _ _ _ _ _ Env Eff Bytes Empty Fit Packet) as Bound.
  split; [exact (conj Eff (fun _ => Bound))|].
  exact (History.finish w _ _ _ _ (ReturnRefund.refund w _ _ _ _ Account Pop (lifetimes _ _ _ _ Bound)) Pop).
Qed.

Corollary returned w start m src s xs o t : ExitHistory.trace w effect start m ->
  accepted effect src s xs m o t -> History.paid w m t -> ExitHistory.trace w effect start t.
Proof. exact (ExitHistory.returned w effect start m src s xs o t). Qed.
End Boundary.

(** An unnamed service has no named receipt. Keep the actual event at
    this cut and require payment for its own memory transition. A helper
    that only changes bytes can pay with History.same. *)
Lemma service_account extra svc w start ge c x e :
  Ledger.account w start (c_mem c) -> OpaqueService.returns extra svc ge c x e ->
  History.paid w (c_mem c) (OpaqueService.after x) ->
  (forall R, edge extra svc R ge [(ge,c_mem c,x)] c (OpaqueService.resume_ir c x e)) /\
  Ledger.account w start (OpaqueService.after x).
Proof.
  intros Account Reply Paid. split; [intro R; now apply service|].
  exact (Ledger.advance _ _ _ _ Account Paid).
Qed.
