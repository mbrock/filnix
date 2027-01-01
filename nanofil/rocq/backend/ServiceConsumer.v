(** After the caller copies a service reply, the next instruction needs
    the execution and allocation history of that reply. The machine
    proof supplies the delivered homes and the stack frame. *)
From Stdlib Require Import List Relations ZArith.
From Nanofil Require Import Syntax Values Memory Semantics Machine Identity Single.
From Backend Require Import Asm Amd64Flow Regs Amd64Compiled Amd64Labels LocatedTyped Amd64Machine
  Amd64Procedure Amd64File Amd64AuditCompiler Located Gimso SelectTerms SelectRep SelectFile
  SelectDriver SelectLiveness SelectInv SelectRouting SelectWindows OpaqueService.
From Backend Require ExitHistory SelectRuntime BufferedOrigin PacketRoot.
From Backend Require ServiceBoundary SharedExit SelectFamilies ServiceProducer.
From Backend Require ServiceReach ServiceTyped ServiceLink ServiceReplay OpenLocated SelectLifetime
  SelectOutermost SelectTyped SelectLocalState SelectRetained SelectBank ReturnCut.
From Backend Require ServiceCutReach.
Import ListNotations.

(** Neither a named reply nor a service reply changes the function that
    started the run. Both keep the stack of local bindings intact. *)
Lemma stack extra svc L ge i d : ServiceBoundary.runs extra svc L ge i d ->
  SelectOutermost.outer d = SelectOutermost.outer i /\
  (SelectLifetime.stack_ok i -> SelectLifetime.stack_ok d).
Proof.
  intros [log Run]. induction Run as [log c d Edge|c|left right c d z _ A _ B].
  - destruct Edge as [c d Step| |]; try (split; [reflexivity|exact (fun H => H)]).
    split; [exact (SelectOutermost.outer_step _ _ _ Step)|].
    destruct Step; [eapply SelectLifetime.names_next|eapply SelectLifetime.names_allocate]; eassumption.
  - now split.
  - split; [exact (eq_trans (proj1 B) (proj1 A))|exact (fun H => proj2 B (proj2 A H))].
Qed.

(** A local instruction extends the checked path without recording a
    service reply. Both the return and the next guard use this fact. *)
Lemma local extra svc L md ge c l next :
  ServiceTyped.reached extra svc (ServiceTyped.checked extra svc L) md ge c l ->
  lreachable ge (layout_of md) l next ->
  ServiceTyped.reached extra svc (ServiceTyped.checked extra svc L) md ge c next.
Proof.
  intros (fuel & init & first & Neg & Start & Run) Tail. exists fuel,init,first.
  split; [exact Neg|]. split; [exact Start|]. eapply rt_trans; [exact Run|].
  clear -Tail. induction Tail; [apply rt_step; exists None; now apply OpenLocated.located_core|apply rt_refl|eapply rt_trans; eassumption].
Qed.

Lemma view extra svc L w md ge c l : program_ok md ge -> SelectRuntime.ready w md c ->
  ServiceTyped.reached extra svc (ServiceTyped.checked extra svc L) md ge c l ->
  ServiceReplay.replay extra svc (ServiceLink.linked extra svc L) md ge c l -> lc_callers l = [] ->
  SelectFamilies.outer_view md ge c l.
Proof.
  intros Program Ready Path Replay Empty.
  pose proof (proj1 (SelectTyped.fixed_inputs w md c (proj1 Program) Ready)) as M.
  assert (Frame : lf_fn (lc_frame l) = call_function c /\
    SelectLifetime.bindings_ok (lf_fn (lc_frame l)) (lf_locals (lc_frame l))).
  { destruct (ServiceReach.live_member extra svc L md ge c l Program M
      (ServiceTyped.linked_reach _ _ _ _ _ _ _ Path)) as
      (d & Link & _ & fuel & init & first & (fr & st & Call & _ & -> & _) & Run).
    destruct (stack _ _ _ _ _ _ Run) as [First Names].
    assert (Start : SelectLifetime.stack_ok (mkConfig fr [] (call_memory c) fuel)).
    { unfold call_frame in Call. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
      injection Call as <-. split; [apply SelectLifetime.bindings_start|constructor]. }
    destruct (Names Start) as [Bound _].
    inversion Link as [f e store ls why pt cs ds m t D Member Callers]; subst.
    cbn [lc_callers] in Empty. subst ds. inversion Callers; subst.
    split; [exact (eq_trans First (proj1 (call_frame_entry (call_function c) (call_arguments c,call_arguments c) fr Call)))|exact Bound]. }
  destruct Frame as [First Names]. split; [exact First|]. split; [exact Names|]. split; [exact (proj1 Replay)|].
  intros next Tail.
  pose proof (local extra svc L md ge c l next Path Tail) as Later.
  split; [exact (ServiceTyped.typed extra svc _ (ServiceTyped.checked_boundary extra svc L) w md ge Program c next Ready Later)|].
  destruct (ServiceReach.live_member extra svc L md ge c next Program M
    (ServiceTyped.linked_reach _ _ _ _ _ _ _ Later)) as (d & Link & _).
  inversion Link; subst. eexists; eassumption.
Qed.

(** The next instruction can use the restored frame without knowing
    whether the service kept the regions or released one of them. *)
Lemma post_copy extra svc L w md os {rt : linkage} (a : addresses rt (output_lines os)) ge
    skip c l pc u next ev (route : routing a) q v :
  let E := ServiceBoundary.effect extra svc L in
  ServiceReach.cut extra svc L md ge w os a true (services route w md) skip c l pc u ->
  ExitHistory.trace w E (call_memory c) (lc_mem l) ->
  lstep_with extra E svc ge (layout_of md) (Some ev) l next ->
  (m_regions (after ev) = m_regions (lc_mem l) \/ exists p, free_res p (lc_mem l) = Some (ok,after ev)) ->
  backed c v -> phase w md os a c next q v ->
  SelectRetained.resident w md c next v -> SelectLocalState.live w md c next v ->
  ServiceReach.cut extra svc L md ge w os a true (services route w md) [] c next q v /\
  ExitHistory.trace w E (call_memory c) (lc_mem next).
Proof.
  intros E Cut Prior Step Op Map Phase Roots Live.
  destruct (ServiceCutReach.advance extra svc L md ge w os a true _ skip c l pc u next ev Cut Prior Step Op)
    as (Path & _ & Replay & Trace & _).
  destruct Cut as [Ready Outside Origin _ _ _ _ _ Program _ Bank].
  split; [|exact Trace]. constructor; try assumption.
  destruct Step as (s0 & s1 & s2 & e & _ & _ & _ & _ & ->).
  destruct Op as [Same|[p Free]].
  - exact (SelectBank.change _ _ _ _ _ Bank Same).
  - exact (SelectBank.free_spare _ _ _ _ _ Bank (Runtime.free_res_lifetime _ _ _ _ Free)).
Qed.

Lemma direct_after extra svc L w md os {rt : linkage} (a : addresses rt (output_lines os)) ge
    skip c l pc u next ev leaf (route : routing a) x q v :
  let E := ServiceBoundary.effect extra svc L in
  ServiceReach.cut extra svc L md ge w os a true (services route w md) skip c l pc u ->
  ExitHistory.trace w E (call_memory c) (lc_mem l) ->
  lstep_with extra E svc ge (layout_of md) (Some ev) l next ->
  (m_regions (after ev) = m_regions (lc_mem l) \/ exists p, free_res p (lc_mem l) = Some (ok,after ev)) ->
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  SelectRuntime.origin_links w rt -> SelectFamilies.fam_return x = true -> site os md x next q ->
  cuts os md q = true -> reaches route c q v -> backed c v -> phase w md os a c next q v ->
  SelectRetained.resident w md c next v -> SelectLocalState.live w md c next v ->
  lc_callers next = nil -> stays_on route (emitted x) ->
  BufferedOrigin.fixed_buffer c = false -> PacketRoot.adapter c = false ->
  run_by route (OutsideStep:=E) FileCall.owned (SharedExit.at_label_by (ServiceBoundary.runs extra svc L) E w ge c)
    ge (layout_of md) (cuts os md) leaf c false next q v.
Proof.
  intros E Cut Prior Step Op Built Unique Origins Ret Site At Prefix Map Phase Roots Live Empty Stay Fixed Adapter.
  destruct (post_copy extra svc L w md os a ge skip c l pc u next ev route q v Cut Prior Step Op Map Phase Roots Live)
    as [Inv Trace].
  pose proof Inv as [Ready _ _ Path Replay _ _ _ Program _ _].
  pose proof (view extra svc L w md ge c next Program Ready Path Replay Empty) as View.
  destruct Program as (V & Plain & Reads & Env).
  assert (Typed : forall b p, SelectRuntime.ready w md b -> reached md ge b p -> located_operands (layout_of md) p).
  { intros b p R (fuel & init & first & Neg & Start & Run).
    exact (SelectTyped.open_operands md ge _ _ _ _ _ _ V Plain Reads (proj1 Env)
      (proj1 (SelectTyped.fixed_inputs _ _ _ V R)) Start
      (SelectTyped.typed_call w md V ge b fuel init first Env R Neg Start) p Run). }
  unfold SharedExit.at_label_by. rewrite Fixed,Adapter.
  pose proof (SelectFamilies.return_preserving_from (OutsideStep:=E) w md os a ge (fun _ _ _ => false) true false
    Built Unique Typed (ServiceBoundary.runs extra svc L) _ _ route Origins V Plain Reads Env x c next q v Ret Site At Prefix Inv
    ltac:(rewrite Empty; exact View)
    (ServiceProducer.replay extra svc L md ge c next (ServiceTyped.linked_reach _ _ _ _ _ _ _ Path)) Stay _
    (ReturnCut.local_by (ServiceBoundary.runs extra svc L) w ge)
    (fun why t o Done => ex_intro _ _ (conj Done (fun k _ => ExitHistory.account _ _ _ _ Trace)))) as Run.
  rewrite Empty in Run. exact (Run leaf).
Qed.
