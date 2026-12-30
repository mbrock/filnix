(** A linked caller follows a file until it reaches a call or a
    return. At each cut we restart the instruction proof with the
    actual run of the caller, including any calls it has completed. *)
From Stdlib Require Import List Bool ZArith Relations.
From Nanofil Require Import Syntax Memory Semantics.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File
  Amd64AuditCompiler Amd64Compiled Amd64Labels Located LocatedAllocation Gimso
  OpenLocated SelectRep SelectFile SelectDriver SelectRouting SelectTrack.
From Backend Require SelectRuntime SelectRun SelectFamilies SelectFileExit SelectTyped OpenIR Regs LocatedTyped SelectLiveness.

From Backend Require SelectScope SelectInv ImageLibraryLines.

Section Driver.
Context (E : OpenIR.effect) (w : SelectRuntime.world) (md : Syntax.module)
  (ge : genv) {rt : linkage} {code : list line} (a : addresses rt code) (r : SelectRun.policy)
  (c : function_call).
Let result := SelectFileExit.file_result E w ge.
Let branch := SelectRun.tree a E r FileCall.owned result ge (layout_of md) c.

(** The caller may arrive in the middle of a group. A leaf names the
    next cut. The second clause expands it only when the processor
    actually reaches that cut. *)
Definition started := exists cut rep,
  (forall p, label_pc code (call_label c) = Some p -> exists l,
    open_reached E md ge c l /\ branch cut rep (cut p) l p (call_machine c)) /\
  forall l p u, SelectRun.prefix r c p u -> branch cut rep (cut p) l p u ->
    branch cut rep false l p u.

End Driver.

Section Listing.
Context (E : OpenIR.effect) (w : SelectRuntime.world) (md : Syntax.module)
  (ge : genv) {rt : linkage} (os : list (list (list line))) (a : addresses rt (output_lines os))
  (mode : routing a) (c : function_call) (s : func -> bool).
Let allowed := fun d => d = c.
Let task := SelectFamilies.row (OutsideStep:=E) w md os a ge false mode allowed.

(** A local return can resume a waiting caller even if an earlier call
    left this file. We check only the selected functions. An indirect
    call that needs a run-time choice still needs its own proof. *)
Definition returns_only := forallb (fun x => negb (s (fn x)) ||
  (negb (SelectFamilies.fam_dynamic md x) &&
    (negb (SelectFamilies.fam_return x) || ImageLibraryLines.ordinary (emitted x)))) (items md).

Lemma return_channel : validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (Regs.module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  environment_of md rt ge -> SelectRuntime.honest w rt -> returns_only = true ->
  SelectFamilies.channel_on (OutsideStep:=E) w md os a ge false mode allowed s.
Proof.
  intros Valid Plain Reads Built Unique Env Honest Checks x d l pc u _ Actual Selected Kind Site Cut Machine Inv.
  unfold returns_only in Checks. pose proof (proj1 (forallb_forall _ _) Checks x (proj1 Site)) as Check.
  cbn beta in Check. rewrite Selected in Check. cbn [negb orb] in Check. apply andb_true_iff in Check as [No Test].
  apply negb_true_iff in No. unfold SelectFamilies.fam_dynamic in No.
  rewrite No,orb_false_r in Kind. rewrite Kind in Test.
  assert (Typed : forall d l, SelectRuntime.ready w md d -> SelectLiveness.reached md ge d l ->
    LocatedTyped.located_operands (layout_of md) l).
  { intros f m Ok (fuel & init & first & Neg & Start & Reach). destruct Env as [Base _].
    exact (SelectTyped.open_operands md ge _ _ _ _ _ _ Valid Plain Reads (proj1 Base)
      (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ok))) Start
      (SelectTyped.typed_call w md Valid ge f fuel init first Base Ok Neg Start) m Reach). }
  destruct (SelectFamilies.return_run_by (OutsideStep:=E) w md os a ge (fun _ _ _ => false) false false Built Unique Typed mode
    (SelectRuntime.linked_origins _ _ Honest) Valid Plain Reads (environment_base _ _ _ Env)
    x d l pc u Kind Site Cut Machine Inv Actual (ImageLibraryLines.plain mode _ Test)) as [Normal|Pair]; [left|now right].
  eapply settle_by with (before:=rep os md (SelectInv.inv_by w md os a ge false mode)); [|exact Normal].
  intros last j v _ [At State]. exists last. split; [apply rt_refl|]. split; [exact At|now left].
Qed.

Theorem start : validated md -> SelectScope.covered_on SelectFamilies.family md s ->
  force_pieces (Regs.module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  environment_of md rt ge -> SelectRuntime.honest w rt -> SelectRuntime.ready w md c -> s (call_function c) = true ->
  returns_outside a c -> services mode w md c ->
  SelectFamilies.channel_on (OutsideStep:=E) w md os a ge false mode allowed s -> Forall task (SelectFamilies.present_for md false false s) ->
  started E w md ge a (policy_of mode) c.
Proof.
  intros Valid (Plain & Reads & Closed & All) Built Unique Env Honest Ready Admit Outside Sites Channel Rows.
  assert (Bound : SelectScope.confined E md ge allowed s).
  { apply SelectScope.reached_inside; [exact (proj1 (environment_base _ _ _ Env))|exact Closed|].
    intros d ->. exact (conj (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))) Admit). }
  assert (Policy : forall d, d = c -> SelectRuntime.ready w md d /\ allowed d /\ s (call_function d) = true).
  { intros d ->. exact (conj Ready (conj eq_refl Admit)). }
  assert (Typed : forall d l, SelectRuntime.ready w md d -> SelectLiveness.reached md ge d l ->
    LocatedTyped.located_operands (layout_of md) l).
  { intros d l Ok (fuel & init & first & Neg & Start & Reach). destruct Env as [Base _].
    exact (SelectTyped.open_operands md ge _ _ _ _ _ _ Valid Plain Reads (proj1 Base)
      (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ok))) Start
      (SelectTyped.typed_call w md Valid ge d fuel init first Base Ok Neg Start) l Reach). }
  destruct (SelectFamilies.simulation_on_for (OutsideStep:=E) w md os a ge false false Built Unique Typed Valid
    mode allowed s (fun _ d => d = c) (SelectFileExit.file_result E w ge) All Bound (fun _ _ _ _ _ h => h)
    Plain Reads Env Honest Policy (SelectFamilies.complete_channel _ _ _ _ _ _ _ _ _ Bound Channel)
    (SelectFamilies.complete_for _ _ _ _ _ false false _ _ _ Bound Rows)) as [Seed Run].
  exists (cuts os md), (rep os md (tracking E md ge allowed (SelectFamilies.settled_by w md os a ge false (services mode w md)))).
  split.
  - intros p At. destruct (Seed c p eq_refl (conj Outside Sites) At) as (fr & st & fuel & _ & _ & _ & Cut & State).
    rewrite Cut. eexists. split; [|apply SelectRun.leaf; exact State]. exact (proj2 (proj2 (proj2 State))).
  - intros l p u Prefix Tree. destruct (cuts os md p) eqn:Cut; [|exact Tree].
    inversion Tree as [l' p' u' [[x Site] State]| | |]; subst.
    apply as_tree. exact (Run x c l p u (SelectFamilies.checked_site_for _ _ _ false false _ _ _ _ _ _ All Bound eq_refl
      (proj2 (proj2 State)) Site) Site Cut Prefix State).
Qed.
End Listing.
