(** The first test can leave the auxiliary flag undefined. The jump
    that follows reads only the zero flag. We use the file proof
    with the choice the processor made for the test. *)
From Stdlib Require Import List String ZArith Bool Relations Lia.
From Nanofil Require Import Syntax Semantics.
From Backend Require ImageViews.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File
  Amd64AuditCompiler Amd64Compiled Amd64Labels Located LocatedAllocation Gimso
  OpenLocated SelectRep SelectFile SelectDriver SelectRouting SelectTrack SelectInv SelectFamilies
  SelectStubExample SelectLinkExample SelectCrossRun SelectCrossImage SelectCrossPair OverrideExample
  OverrideSupply OverrideEntries.
From Backend Require SelectRuntime SelectRun SelectFileExit SelectTyped OpenIR Regs LocatedTyped SelectLiveness
  OverrideReplay OverrideSites ImagePolicy.
Import ListNotations.
Local Open Scope string_scope.

Definition test := Ins "test" (Some "l") [OReg "r10d"; OReg "r10d"].
Definition jump := Ins "je" None [OSym (ELit (LSym ".Louter.invoke"))].
Definition os := pieces md.
Definition ge := SelectStubExample.env.
Definition lo := layout_of md.
Definition result := SelectFileExit.file_result E shared ge.
Definition plain := rep os md (inv shared md os caller ge false).
Definition run h := @segment E FileCall.owned result _ _ caller (fun _ _ => h) ge lo (cuts os md) plain call.

Lemma one h l p u op suf args : let line := Ins op suf args in
  nth_error SelectStubExample.code p = Some line -> run h false l p u ->
  line_permission FileCall.owned caller ge lo call l u line /\
  (forall j v, file_step caller h p line u = Some (Go j,v) ->
    exists m, open_lreachable E ge lo l m /\ run h (cuts os md j) m j v) /\
  (forall why v, file_step caller h p line u = Some (Halt why,v) -> finished result ge lo call l why v) /\
  (exists act v, file_step caller h p line u = Some (act,v)).
Proof.
  intros line At Run. unfold line in *. inversion Run; subst; try congruence.
  match goal with H : nth_error _ _ = Some (Ins _ _ _) |- _ => rewrite At in H; injection H as -> -> -> end.
  split; [assumption|]. split; [|split]; match goal with H : forall _ : nat, _ |- _ => first [exact (H O)|fail 1] end.
Qed.

Lemma file_branch x l pc u : fam_branch x = true -> site os md x l pc -> cuts os md pc = true ->
  amd64_reaches caller call pc u -> inv shared md os caller ge false call l pc u -> forall h, run h false l pc u.
Proof.
  intros Kind Site Cut Reach Inv h. destruct (files_good source_id) as (V & [P [R _]] & (_ & _ & _ & Unique) & Env).
  assert (Base : program_environment md ge) by exact (environment_base _ _ _ Env).
  apply (forget_regions (FileRun caller (fun _ _ => h))).
  refine (branch_run (OutsideStep:=E) shared md os caller ge (fun _ _ => h) false eq_refl Unique _ V P R Base
    (proj1 first_call) x call l pc u Kind Site Cut Reach Inv).
  intros f m Ok (fuel & init & first & Neg & Start & Path).
  exact (SelectTyped.open_operands md ge _ _ _ _ _ _ V P R (proj1 Base)
    (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ok))) Start
    (SelectTyped.typed_call shared md V ge f fuel init first Base Ok Neg Start) m Path).
Qed.

Lemma position x l pc : fam_branch x = true -> site os md x l pc -> pc = 19%nat.
Proof.
  intros Kind [X [_ [_ Match]]].
  assert (All : forallb (fun y => negb (fam_branch y) || Nat.eqb (SelectDriver.start os y) 19) (items md) = true) by (vm_compute; reflexivity).
  apply forallb_forall with (x:=x) in All; [|exact X]. rewrite Kind in All. apply Nat.eqb_eq in All.
  clear X. unfold fam_branch in Kind. unfold matches in Match. destruct (SelectDriver.action x); try discriminate Kind.
  destruct (lf_at _); try contradiction. now rewrite (proj1 Match).
Qed.

Lemma taken log u h j v : FunctionImage.reaches pair locate relocate source_id call log source_id 19 u ->
  file_step caller h 19 test u = Some (Go j,v) ->
  j = 20%nat /\ forall bits, option_map fst (file_step caller bits 20 jump v) = Some (Go 30).
Proof.
  intros Run Step. destruct (OverrideReplay.checkpoint _ _ _ Run eq_refl) as (hs & Eq & _).
  assert (State : snd (OverrideReplay.replay 14 hs) = u) by exact (f_equal (@snd _ machine) Eq).
  assert (Both : match file_step caller h 19 test (snd (OverrideReplay.replay 14 hs)) with
    | Some (Go q,t) => q = 20%nat /\ forall bits, option_map fst (file_step caller bits 20 jump t) = Some (Go 30)
    | _ => False end) by (vm_compute; repeat constructor).
  now rewrite State,Step in Both.
Qed.

Section Image.
Context (Linked : FunctionImage.image_linked pair locate units relocate)
  (Services : FunctionImage.services_at pair locate (ImageViews.constant shared) source_id).
Let r := routed Linked Services.
Let current := inv_by shared md os caller ge false r.
Let tree := SelectRun.tree caller E (policy_of r) FileCall.owned result ge lo call (cuts os md) (rep os md current).

Lemma end_branch h l p u : run h true l p u -> tree true l p u.
Proof.
  intro Run. inversion Run; subst. apply SelectRun.leaf.
  match goal with H : plain _ _ _ _ |- _ => destruct H as [Site Inv] end.
  split; [exact Site|]. destruct Inv as [Ready [Outside _] Origin Path Replay Back Phase Roots Good Live].
  constructor; try assumption. split; [exact Outside|].
  exact (ImagePolicy.sites pair locate relocate shared source_id call OverrideSites.first_sites).
Qed.

Theorem branch : task E r fam_branch.
Proof.
  intros x c l p u -> _ Kind Site Cut Machine Inv. pose proof (position _ _ _ Kind Site) as Eq. subst p.
  destruct Machine as (log & Reach & _). destruct (OverrideReplay.checkpoint _ _ _ Reach eq_refl) as (_ & _ & Empty).
  assert (State : inv shared md os caller ge false call l 19 u).
  { destruct Inv as [Ready [Outside _] Origin Path Replay Back Phase Roots Good Live].
    constructor; try assumption. split; [exact Outside|exact (proj2 (proj1 (proj2 first_call)))]. }
  pose proof (file_branch _ _ _ _ Kind Site Cut (proj2 (OverrideReplay.local_prefix _ _ _ _ Reach (Empty ltac:(vm_compute; lia)))) State) as File.
  assert (First : nth_error SelectStubExample.code 19 = Some test) by reflexivity.
  assert (Next : nth_error SelectStubExample.code 20 = Some jump) by reflexivity.
  change (tree false l 19 u).
  eapply SelectRun.local_step; [exact First|exact (proj1 (one _ _ _ _ _ _ _ First (File (quiet 0 0))))|reflexivity| | |].
  - intros h j v _ Step. destruct (taken _ _ _ _ _ Reach Step) as [-> Target].
    destruct (proj1 (proj2 (one _ _ _ _ _ _ _ First (File h))) _ _ Step) as (m & Path & Tail).
    exists m. split; [exact Path|]. change (run h false m 20 v) in Tail.
    destruct (one _ _ _ _ _ _ _ Next Tail) as (Permit & GoTo & Halted & Progress).
    change (tree false m 20 v). eapply SelectRun.local_step; [exact Next|exact Permit|reflexivity| | |].
    + intros bits q t _ Move. specialize (Target bits). unfold jump in Target. rewrite Move in Target. injection Target as ->.
      destruct (GoTo 30%nat t Move) as (last & Steps & End). exists last. split; [exact Steps|].
      exact (end_branch h last 30 t End).
    + intros bits why t _ Stop. exact (Halted why t Stop).
    + intros bits _. exact Progress.
  - intros h why v _ Stop. exact (proj1 (proj2 (proj2 (one _ _ _ _ _ _ _ First (File h)))) why v Stop).
  - intros h _. exact (proj2 (proj2 (proj2 (one _ _ _ _ _ _ _ First (File h))))).
Qed.
End Image.
