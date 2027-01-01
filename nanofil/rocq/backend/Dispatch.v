(** Most instructions leave the region table unchanged. The driver
    uses that fact to carry the caller's reservations to the next cut.
    When an instruction allocates an object, the driver instead records
    where the machine found the space. *)
From Stdlib Require Import List Bool String ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Amd64Word Amd64Machine Amd64Flow Amd64File Amd64Compiled Amd64Labels
  Amd64AuditCompiler Amd64AuditInterface Amd64StaticUsesLines Located LocatedAllocation LocatedTyped Gimso SelectRep
  SelectFile SelectTerms SelectRouting SelectInv SelectDriver SelectFamilies SelectHomes Regs Layout SelectWindows.
From Backend Require LinkedIR SelectRuntime SelectScope SelectAllocRun SelectLocalRun Lift ExitHistory ReturnCut.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section PrivateRoots.
Context {extra : list Values.ptr}.
Definition plain : list (plan_item -> bool) :=
  [fam_entry; fam_body; SelectAdjust.fam_adjust; SelectAddress.fam_address;
   SelectCompare.fam_compare; SelectPredicate.fam_predicate; SelectExtend.fam_extend;
   SelectWiden.fam_widen; SelectArith.fam_add; SelectALU.fam_alu; SelectCount.fam_shift;
   SelectMemoryALU.fam_spill; SelectThree.fam_three; SelectStaged.fam_staged;
   SelectShortcut.fam_shortcut; SelectDivide.fam_divide; SelectChoice.family; SelectFloat.fam_float;
   SelectBinaryFloat.fam_binary_float; SelectSign.fam_sign; SelectParity.fam_parity;
   SelectTruncate.fam_truncate; SelectFence.fam_fence; SelectUnreachable.fam_unreachable;
   SelectLoadForm.fam_load; SelectPointerForm.fam_pointer_load; SelectStoreForm.fam_store;
   SelectCasForm.fam_cas; SelectNullLoad.fam_null_load; SelectTouch.fam_touch;
   SelectCursorForm.fam_snapshot; SelectCursorForm.fam_consume;
   fam_flight; fam_copy; fam_jump; fam_branch; fam_phi; SelectConstPhi.fam_goto_phi;
   SelectSpan.fam_span; SelectUnsigned.fam_unsigned; SelectRestore.fam_restore;
   fam_fused; SelectPair.fam_pair checked_edge; SelectLocalForm.fam_local_access;
   SelectClearForm.fam_clear; SelectClearForm.fam_variable; SelectClearForm.fam_atomic_store;
   SelectForwardForm.fam_forward; SelectPollStep.accepts].

Definition handles (_ : Syntax.module) (x : plan_item) :=
  SelectAllocForm.fam_alloc x || SelectLocalInit.fam_local x || existsb (fun test => test x) plain.

Section Execution.
Variable L : LinkedIR.links.
Variable w : SelectRuntime.world.
Variable md : Syntax.module.
Variable os : list (list (list line)).
Context {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (mode : routing a).
Variable borrowed : bool.
Variable E : OpenIR.effect.
Let result := ReturnCut.result_by (Gimso.ir_runs E) w ge.
Let state := inv_by w md os a ge borrowed mode.
Hypothesis Valid : validated md.
Hypothesis Plain : plain_module md.
Hypothesis Keep : no_dropped_reads md.
Hypothesis Built : force_pieces (module_code_allocated md) = Some os.
Hypothesis Unique : unique_labels (output_lines os) = true.
Hypothesis Honest : SelectRuntime.honest w rt.
Hypothesis Typed : forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l.

(** Each test in the list has a selection proof that preserves regions.
    The proof also covers traps, which need no later reservation. *)
Lemma rows {F : OpenIR.effect} (Environment : program_environment md ge) : Forall (SelectInv.preserving_by (OutsideStep:=F) w md os a ge borrowed mode (result:=result)) plain.
Proof.
  pose proof (SelectRuntime.linked_origins _ _ Honest) as Origins.
  assert (Failure : FileCall.accepts_failure result).
  { intros c v o m H. exists []. split; [split; [exact H|discriminate]|discriminate]. }
  unfold plain. repeat apply Forall_cons; [..|apply Forall_nil].
  - exact (SelectFamilies.entry_run_by w md os a ge (fun _ _ _ => false) borrowed false Built (ReturnCut.local_by (Gimso.ir_runs E) w ge) mode Honest).
  - exact (SelectFamilies.body_run_by w md os a ge (fun _ _ _ => false) borrowed false Built (ReturnCut.local_by (Gimso.ir_runs E) w ge) mode Honest).
  - exact (SelectAdjust.run_adjust_by w md os a ge mode Valid Built Typed Origins).
  - exact (SelectAddress.run_address_by w md os a ge mode Valid Plain Keep Built Typed Origins).
  - exact (SelectCompare.run_compare_by w md os a ge mode Valid Plain Keep Built Typed Origins).
  - exact (SelectPredicate.run_predicate_by w md os a ge mode Valid Plain Keep Built Typed Origins).
  - exact (SelectExtend.run_extend_by w md os a ge mode Valid Plain Keep Built Typed Origins).
  - exact (SelectWiden.run_widen_by w md os a ge mode Valid Plain Keep Built Typed Origins).
  - exact (SelectArith.run_add_by w md os a ge mode Valid Plain Keep Built Typed Origins).
  - exact (SelectALU.run_alu_by w md os a ge mode Valid Plain Keep Built Typed Origins).
  - exact (SelectCount.run_shift_by w md os a ge mode Valid Plain Keep Built Typed Origins).
  - exact (SelectMemoryALU.run_spill_by w md os a ge mode Valid Plain Keep Built Typed Origins).
  - exact (SelectThree.run_three_by w md os a ge mode Valid Plain Keep Built Typed Origins).
  - exact (SelectStaged.run_staged_by w md os a ge mode Valid Plain Keep Built Typed Origins).
  - exact (SelectShortcut.run_shortcut_by w md os a ge mode Valid Plain Keep Built Typed Origins).
  - exact (SelectDivide.run_divide_by w md os a ge mode Valid Plain Keep Built Typed Origins).
  - exact (SelectChoice.run_by w md os a ge mode Valid Plain Keep Built Typed Origins).
  - exact (SelectFloat.run_float_by w md os a ge mode Valid Plain Keep Built Typed Origins).
  - exact (SelectBinaryFloat.run_binary_float_by w md os a ge mode Valid Plain Keep Built Typed Origins).
  - exact (SelectSign.run_sign_by w md os a ge mode Valid Plain Keep Built Typed Origins).
  - exact (SelectParity.run_parity_by w md os a ge mode Valid Plain Keep Built Typed Origins).
  - exact (SelectTruncate.run_truncate_by w md os a ge mode Valid Plain Keep Built Typed Origins).
  - exact (SelectFence.run_fence_by w md os a ge mode Built Origins).
  - exact (SelectUnreachable.run_unreachable w md os a ge mode Built Unique).
  - exact (SelectLoad.load_run_by w md os a ge mode Failure Honest Valid Built Unique Typed).
  - exact (SelectPointerLoad.pointer_load_run_by w md os a ge (fun _ _ _ => false) mode Failure Honest Valid Built Unique Typed
      (fun y Y => origin_address md os a Built y "c"%string Y (or_introl eq_refl))).
  - exact (SelectStore.store_run_by w md os a ge mode Failure Honest Valid Built Unique Typed).
  - exact (SelectCas.cas_run_by w md os a ge mode Failure Honest Valid Built Unique Typed).
  - exact (SelectNullLoad.run_null_load_by Failure w md os a ge mode Built Unique Typed).
  - exact (SelectTouch.run_touch_by Failure w md os a ge mode Honest Built Unique Typed).
  - exact (SelectSnapshot.snapshot_run_by w md os a ge mode Honest Built).
  - exact (SelectConsume.consume_run w md os a ge mode Honest Built Unique).
  - exact (flight_run_by w md os a ge borrowed false Built Typed Valid mode Origins).
  - exact (copy_run_by w md os a ge borrowed false Built Typed Valid mode Origins).
  - exact (jump_run_by w md os a ge borrowed Built Unique Valid Plain Keep Environment mode Origins).
  - exact (branch_run_by w md os a ge borrowed Built Unique Typed Valid Plain Keep Environment mode Honest).
  - exact (phi_run_by w md os a ge borrowed Built Unique Valid mode Origins Plain Keep Environment).
  - exact (SelectConstPhi.run_goto_phi_by w md os a ge mode (jump_start_by w md os a ge borrowed Built mode)
      (goto_local md ge) Valid Plain Keep Environment Unique Built Origins).
  - exact (SelectSpan.run_span_by w md os a ge mode Honest Valid Plain Keep Built Unique Typed).
  - exact (SelectUnsigned.run_unsigned_by w md os a ge mode Valid Plain Keep Built Unique Typed Origins).
  - exact (SelectRestore.run_restore_by w md os a ge mode Valid Plain Keep Built Unique Typed Origins).
  - exact (fused_run_by w md os a ge borrowed Built Unique Typed Valid Plain Keep Environment mode Honest).
  - exact (pair_run_by w md os a ge borrowed Built Unique Typed Valid Plain Keep Environment mode Honest).
  - exact (SelectLocalAccessRun.run_local_access_by w md os a ge mode Built Unique Typed Origins).
  - exact (SelectClear.clear_run_by w md os a ge mode Failure Honest Valid Built Unique Typed).
  - exact (SelectClear.variable_run_by w md os a ge mode Failure Honest Valid Built Unique Typed).
  - exact (SelectClear.atomic_store_run_by w md os a ge mode Failure Honest Valid Built Unique Typed).
  - exact (SelectForward.forward_run_by w md os a ge (fun _ _ _ => false) mode Valid Built Unique Typed Origins).
  - exact (polling_by w md os a ge borrowed Built Unique mode Plain Keep Environment Honest).
Qed.

(** For a heap object, we record the address the allocator returned.
    For a local object, we check that it fits inside the frame. *)
Theorem dispatch_by {F : OpenIR.effect} (Environment : program_environment md ge) x c l pc u
    (P : Memory.mem -> Prop) :
  (forall t, m_regions t = m_regions (lc_mem l) -> P t) ->
  (forall q base, P (allocated (lc_mem l) q base)) -> handles md x = true ->
  site os md x l pc -> cuts os md pc = true -> reaches mode c pc u -> Lift.recorded (extra:=extra) w L state c l pc u ->
  run_by mode (OutsideStep:=F) FileCall.owned result ge (layout_of md) (cuts os md)
    (fun k r j v => P (lc_mem r) /\ rep os md (Lift.recorded (extra:=extra) w L state) k r j v) c false l pc u.
Proof.
  intros Same Grant Ok Site Cut Reach [Before Inv]. unfold handles in Ok. rewrite !orb_true_iff in Ok.
  destruct Ok as [[Heap|Local]|Other].
  - eapply settle_by; [|refine (SelectAllocRun.alloc_run_with w md os a ge mode Honest Valid Built Unique
      x c l pc u Heap Site Cut Reach Inv (fun m _ => P m /\ ExitHistory.trace w (LinkedIR.E_link_roots extra L) (call_memory c) m) _)].
    + intros last j v _ [[New History] [Point Next]]. exists last. split; [apply rt_refl|exact (conj New (conj Point (conj History Next)))].
    + intros ord eb off idx d al n src v t p sym size base Act Loc Path At Hist Call Returned Arg Fresh.
      split; [apply Grant|]. rewrite <- Arg. exact (ExitHistory.grant w (LinkedIR.E_link_roots extra L) _ _ rt v t (al >=? sixteen) al Before Honest Hist Call Returned).
  - refine (SelectLocalRun.run_local_with w md os a ge mode Built (SelectRuntime.linked_origins _ _ Honest)
      x c l pc u Local Site Cut Reach Inv _ _).
    intros base n r j v Bounds Size High Memory [Point Next]. split; [rewrite Memory; apply Grant|]. split; [exact Point|]. split; [|exact Next].
    rewrite Memory. exact (ExitHistory.local w (LinkedIR.E_link_roots extra L) _ _ base n Before Bounds Size High).
  - apply existsb_exists in Other as (test & Member & Good). pose proof (rows (F:=F) Environment) as All.
    rewrite Forall_forall in All. eapply settle_by; [|exact (All test Member x c l pc u Good Site Cut Reach Inv)].
    intros last j v _ [Eq [Point Next]]. exists last. split; [apply rt_refl|].
    exact (conj (Same _ Eq) (conj Point (conj (ExitHistory.same _ _ _ _ _ Before Eq) Next))).
Qed.

Theorem dispatch (Environment : program_environment md ge) x c l pc u : handles md x = true ->
  site os md x l pc -> cuts os md pc = true -> reaches mode c pc u -> Lift.recorded (extra:=extra) w L state c l pc u ->
  run_by mode (OutsideStep:=E) FileCall.owned result ge (layout_of md) (cuts os md)
    (rep os md (Lift.recorded (extra:=extra) w L state)) c false l pc u.
Proof.
  intros Ok Site Cut Reach Inv. eapply settle_by;
    [|exact (dispatch_by Environment x c l pc u (fun _ => True) (fun _ _ => I) (fun _ _ => I) Ok Site Cut Reach Inv)].
  intros last j v _ [_ Post]. exists last. split; [apply rt_refl|exact Post].
Qed.

(** The entry proof loads the arguments once. The history starts in
    the call's own memory, before any local allocation. *)
Theorem seeded s enabled : SelectScope.all_on (family_with borrowed enabled) md s = true ->
  program_environment md ge ->
  family_by (OutsideStep:=E) handles (fun prog c => SelectRuntime.ready w prog c /\ s (call_function c) = true)
    FileCall.owned result md os a mode (services mode w md) ge (Lift.recorded (extra:=extra) w L state).
Proof.
  intros Checks Env. constructor; [|exact (dispatch Env)].
  intros c pc [Ready Selected] Outside At.
  destruct (seed_entry w md os a ge borrowed enabled Built Unique mode s c pc Checks
    (conj Valid (conj Plain (conj Keep Env))) Ready Selected Outside At) as (fr & st & x & Frame & Load & Cut & Site & _ & State).
  exists fr,st,(-1). split; [exact Frame|]. split; [lia|]. split; [exact Load|]. split; [exact Cut|].
  split; [now exists x|]. split; [apply ExitHistory.begin|exact State].
Qed.
End Execution.
End PrivateRoots.
