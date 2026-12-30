(** A named library call runs to the end of the thunk before the
    caller takes another step. We rule out an intermediate return
    point and recover the sources of the arguments from the IR run. *)
From Stdlib Require Import List String Bool ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics Machine Dominance Steps ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Emit EmitInst Amd64ProcedureLoop Amd64AuditCompiler
  Amd64File Located LocatedAllocation LocatedLive LocatedCuts LocatedNeed Gimso SelectRep SelectDriver
  SelectCall SelectDirect SelectReservation SelectImportLane SelectInv SelectImportRoots SelectImportLive
  OpenIR OpenLocated InitialCaps InitialStep Flavours.
From Backend Require SelectMixedCaller SelectRuntime SelectLiveness Marked SelectLibrary.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Lemma outside_only os md x rc target dst d ws :
  label_pc (output_lines os) target = Some dst ->
  (entry_at os md dst || variadic_thunk md (ins0 "call" [sym target])) = false ->
  emitted x = direct_lines rc false ws target ++ rfast_result rc Registers (channels_of d) ->
  resumes os md x = [].
Proof.
  intros Label External Code. rewrite SelectMixedCaller.invoke_lines,<- app_assoc in Code.
  assert (Call : plan_call os md (ins0 "call" [sym target]) = false).
  { unfold plan_call. change (local_call _ _) with (label_pc (output_lines os) target). now rewrite Label. }
  apply length_zero_iff_nil. destruct (resumes os md x) as [|pc tail] eqn:R; [reflexivity|].
  assert (Here : In pc (resumes os md x)) by (rewrite R; now left).
  apply numbered_in in Here as (i & line & At & Member). apply nth_error_In in At.
  rewrite Code in At. apply in_app_iff in At as [At|At].
  - unfold SelectMixedCaller.invoke in At. apply in_app_iff in At as [At|At].
    + pose proof (proj1 (Forall_forall _ _) (mixed_free rc ws (output_lines os)) line At) as Free.
      now rewrite (uninterrupted_line _ md _ Free) in Member.
    + unfold direct_lines,rfast_call in At. cbn [typed_locations map bank_locations] in At.
      unfold entry_call,slot_load,with_slot in At. destruct (slot _ _) in At;
        destruct At as [<-|[<-|[<-|[]]]]; try contradiction; now rewrite Call in Member.
  - pose proof (proj1 (forallb_forall _ _) (result_free os md rc d (reservation ws)) line At) as Free.
    apply negb_true_iff in Free. now rewrite Free in Member.
Qed.

(** At entry, object capabilities in arguments and memory name existing
    non-stack regions. Globals name global data, and every pointer to
    the same object agrees on its read-only flag. Otherwise an outside
    function could already hold a pointer to a local that the caller
    has yet to allocate.

    The free equation requires the runtime and the IR to agree on
    every pointer passed to [free]. They disagree when a program
    frees a thread-local variable. The IR traps and Fil-C returns.
    The example in b-2026-12-30-free-thread-local shows both results. *)
Definition initial ge c := initially ge c /\ Marked.deallocator ge.

Definition caller_ready ge w program c := SelectRuntime.ready w program c /\ initial ge c.

Definition links ge s w table rt asm a program env :=
  env = ge /\ SelectLibrary.links_on s Flavours.flagged w table rt asm a program env.

Lemma call_sources w md ge c l site xs :
  program_ok md ge -> SelectRuntime.ready w md c -> initial ge c ->
  open_reached flagged md ge c l -> open_site ge (config_of (layout_of md) l) site ->
  map_option (arg_x ge (view (lo_place (layout_of md) (lf_fn (lc_frame l))) (lf_store (lc_frame l))))
    (site_args site) = Some xs -> sources_ok ge xs (lc_mem l).
Proof.
  intros (V & Plain & Reads & Env) Ready [Init Free] (fuel & start & first & Neg & Start & Path) Site Args.
  destruct (open_allocated_run _ _ V Plain Reads _ _ _ _ _ _ _ (proj1 Env)
    (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))) Start _ Path) as (state & Run & Inv).
  destruct Start as (fr & st & Frame & Load & -> & _).
  pose proof (flagged_run _ _ _ _ _ V (proj1 Env) Free
    (fun g s ys m o t E => safe_keeps _ _ _ _ _ _ (proj1 E))
    (fun g s ys m o t E => safe_canonical _ _ _ _ _ _ (proj1 E)) flagged_keeps Run
    (source_entry _ _ _ _ _ _ V Env Ready Init Frame)) as Good.
  pose proof (source_site _ _ _ _ _ V Plain Reads Inv Site) as Actual.
  destruct (site_instruction _ _ _ Site) as (_ & i & At & Kind).
  destruct Inv as [f e store ls why pt cs ds m fuel' D M Stack R Cov A].
  cbn [config_of frame_of c_frame fr_at lc_frame lf_at] in At. subst pt.
  refine (proj1 (at_call ge _ site xs ltac:(rewrite (proj1 Env); exact V) Good Actual _)).
  rewrite <- Args.
  pose proof (SelectLiveness.needed_layout md V Plain Reads) as Layout.
  destruct Kind as [->|[q ->]].
  - apply (LocatedLive.arguments _ _ _ (Global (site_name site))).
    intros n U. apply A. split; [exact (operands _ _ _ _ V M R n U)|exact (proj1 (reads _ _ _ Layout _ _ _ M R) n U)].
  - apply (LocatedLive.arguments _ _ _ (Tmp q)).
    intros n U. apply A. split; [exact (operands _ _ _ _ V M R n U)|exact (proj1 (reads _ _ _ Layout _ _ _ M R) n U)].
Qed.
