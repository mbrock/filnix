(** A direct body can finish after a service returns without giving the
    service a symbol. The replay follows the allocated execution through
    the last source location. The caller receives the resulting IR path
    and the allocation account for that same return. *)
From Stdlib Require Import List ZArith Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Amd64Flow Regs Amd64Compiled Amd64Labels LocatedTyped Amd64Machine Amd64Procedure Amd64File Amd64AuditCompiler
  Located LocatedAllocation LocatedLive LocatedNeed Gimso SelectTerms SelectRep SelectFile
  SelectDriver SelectLiveness SelectInv SelectRouting SelectWindows.
From Backend Require ServiceReach ServiceLink ServiceReplay ServiceBoundary OpenLocated SelectFileExit
  LinkedIR ExitHistory SelectRuntime SelectFamilies ReturnCut SharedExit BufferedOrigin PacketRoot.
Local Open Scope Z_scope.

Section Producer.
Variable extra : list Values.ptr.
Variable svc : OpaqueService.service.
Variable L : LinkedIR.links.
Local Abbreviation run := (ServiceBoundary.runs extra svc L).
Local Abbreviation E := (ServiceBoundary.effect extra svc L).
Local Abbreviation R := (ServiceLink.linked extra svc L).

Definition reached := ServiceReach.reached extra svc L.

Lemma replay md ge c l : reached md ge c l -> SelectFileExit.replay run md ge c l.
Proof.
  intros (fuel & init & first & Neg & Start & Run) last Tail Member (V & Plain & Reads & Env).
  assert (More : ServiceReplay.located_run extra svc R ge (layout_of md) l last).
  { clear Run. induction Tail.
    - apply rt_step. exists None. now apply OpenLocated.located_core.
    - apply rt_refl.
    - eapply rt_trans; eassumption. }
  destruct (ServiceReplay.allocated extra svc R md V Plain Reads _ _ _ _ _ _ _ (proj1 Env) Member Start last
    (rt_trans _ _ _ _ _ Run More)) as (ir & log & Steps & _ & Inv & _).
  destruct Env as [<- _].
  destruct (observe needed _ ge _ _ (needed_layout _ V Plain Reads) V Inv) as [Match Final].
  destruct Start as (fr & st & Frame & Load & -> & _). exists fr,fuel,ir.
  split; [exact Frame|]. split; [exact Neg|]. split; [now exists log|now split].
Qed.

(** A return in a direct body uses neither adapter result convention.
    The segment still needs the machine invariant at the cut. *)
Theorem direct w md os {rt : linkage} (a : addresses rt (output_lines os)) ge
    leaf (route : routing a) c x l pc u :
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  (forall b p, SelectRuntime.ready w md b -> SelectLiveness.reached md ge b p -> located_operands (layout_of md) p) ->
  SelectRuntime.origin_links w rt -> validated md -> plain_module md -> no_dropped_reads md ->
  program_environment md ge -> SelectFamilies.fam_return x = true -> site os md x l pc ->
  cuts os md pc = true -> reaches route c pc u -> inv_by w md os a ge true route c l pc u ->
  reached md ge c l -> lc_callers l = nil -> stays_on route (emitted x) ->
  ExitHistory.trace w E (call_memory c) (lc_mem l) ->
  BufferedOrigin.fixed_buffer c = false -> PacketRoot.adapter c = false ->
  run_by route (OutsideStep:=E) FileCall.owned (SharedExit.at_label_by run E w ge c)
    ge (layout_of md) (cuts os md) leaf c false l pc u.
Proof.
  intros Built Unique Typed Origins V Plain Reads Env Ret Site Cut Prefix Inv Actual Empty Stay Trace Fixed Adapter.
  unfold SharedExit.at_label_by. rewrite Fixed,Adapter.
  exact (SelectFamilies.return_top_at_by (OutsideStep:=E) w md os a ge (fun _ _ _ => false) true false
    Built Unique Typed run leaf route Origins V Plain Reads Env x c l pc u Ret Site Cut Prefix Inv
    (replay _ _ _ _ Actual) Empty Stay _ (ReturnCut.local_by run w ge)
    (fun why v o Done => ex_intro _ _ (conj Done (fun k _ => ExitHistory.account _ _ _ _ Trace)))).
Qed.
End Producer.
