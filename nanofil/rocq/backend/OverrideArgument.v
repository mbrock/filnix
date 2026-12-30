(** A call in the invoke block is the only instruction in this IR
    function. Until the import, the caller has its original memory
    and the argument it received at entry. *)
From Stdlib Require Import List String ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance Single ExternalMachine.
From Backend Require Import Asm Layout Located LocatedAllocation LocatedLive LocatedNeed LocatedCuts LocatedCoverage
  Gimso OpenIR OpenLocated OpenReplay SelectRuntime SelectDriver SelectTerms SelectRep SelectLayout SelectFamilies
  SelectStubExample SelectLinkExample SelectCrossImage SelectCrossExample SelectCrossPair OverrideSupply OverrideEntries OverrideBranch.
From Backend Require SelectLiveness SelectDirect.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition f := SelectStubExample.Body.outer.
Definition args := [(TAtom "x",WInt 0)].
Definition invoke := Exec (site_label edge) [Call (site_result edge) (Global inner) (site_args edge)] (site_jump edge).
Definition state_at pt fuel := mkConfig (mkFrame f args [] None pt) [] ArenaEntry.m fuel.
Definition start := TAtom "start".
Inductive stage : config -> Prop :=
| begin_at z : stage (state_at (Enter start None) z)
| branch_at z : stage (state_at (Exec start [] (JBranch (Tmp (TAtom "x")) (To (TAtom "stop")) (To (site_label edge)))) z)
| enter_at z : stage (state_at (Enter (site_label edge) (Some start)) z)
| call_at z : stage (state_at invoke z)
| return_at z e m : stage (mkConfig (mkFrame f e [] None (Exec (site_label edge) [] (site_jump edge))) [] m z).

Section Effect.
Variable E : OpenIR.effect.
Lemma advance c d : open_step E ge c d -> stage c -> stage d.
Proof.
  intros Move Stage. destruct Move as [c d Core|c site xs o m e Site _ _ _].
  - destruct Core as [c d Step|c q k b Step _]; destruct Stage;
      try (unfold Semantics.step in Step; cbn [state_at c_fuel c_frame fr_at] in Step; destruct (z =? 0) eqn:Z0; [discriminate|]);
      try discriminate; try (injection Step as <-; constructor).
    all: cbn [Semantics.step jump_step c_frame fr_at fr_doomed fr_fn fr_env site_jump edge f SelectStubExample.Body.outer fn_ret] in Step;
      destruct (value_x ge e W (Tmp (TAtom "y"))); discriminate.
  - destruct (site_instruction _ _ _ Site) as (_ & i & At & _).
    destruct Stage; try discriminate. cbn [state_at c_frame fr_at invoke] in At.
    injection At as A _ B C. unfold resume_external. rewrite <- A,<- B,<- C. constructor.
Qed.

Lemma argument l : open_reached E md ge call l ->
  (exists b i rest j, lf_at (lc_frame l) = Exec b (i::rest) j) ->
  exists st fuel, l = mkLConfig (mkLFrame f st [] None invoke) [] ArenaEntry.m fuel /\
    map_option (arg_x ge (view (lo_place lo f) st)) (site_args edge) = Some [WInt 0].
Proof.
  intros Run Nonempty. destruct (files_good source_id) as (V & [P [R _]] & _ & Env).
  destruct (open_reached_live E shared md ge call l V P R (environment_base _ _ _ Env) caller_ready Run)
    as (c & Inv & _ & fr & fuel & Frame & History).
  assert (Stage : stage c).
  { assert (Begin : stage (mkConfig fr [] (SelectTerms.call_memory call) fuel)).
    { change (Some (mkFrame f args [] None (Enter start None)) = Some fr) in Frame. injection Frame as <-. constructor. }
    clear -History Begin. revert Begin. induction History; eauto using advance. }
  clear History Run. destruct Inv as [g e st ls why pt cs ds m z D Member Stack Ready Cov Agree].
  destruct Nonempty as (b & i & rest & j & At). cbn [lc_frame lf_at] in At. subst pt.
  inversion Stage; subst. destruct ds; inversion Stack.
  exists st,z. split; [reflexivity|].
  pose proof (SelectLiveness.needed_layout md V P R) as Layout.
  rewrite <- (LocatedLive.arguments ge args _ (Global inner) (site_args edge)); [reflexivity|].
  intros n N. apply Agree. split; [exact (operands _ _ _ _ V Member Ready n N)|exact (proj1 (reads _ _ _ Layout _ _ _ Member Ready) n N)].
Qed.
End Effect.

From Backend Require SelectAccessSource.
Lemma outside x l p : fam_outside md x = true -> site os md x l p ->
  p = 30%nat /\ exists b i rest j, lf_at (lc_frame l) = Exec b (i::rest) j.
Proof.
  intros Kind [X [_ [_ Match]]].
  assert (All : forallb (fun y => negb (fam_outside md y) ||
    (Nat.eqb (SelectDriver.start os y) 30 && Nat.eqb (List.length (resumes os md y)) 0 &&
     match action y with Instruction _ _ _ op => Nat.eqb (SelectAccessSource.source_count op) 1 | _ => false end))
    (items md) = true) by (vm_compute; reflexivity).
  apply forallb_forall with (x:=x) in All; [|exact X]. rewrite Kind in All. cbn [negb orb] in All.
  rewrite !andb_true_iff,!Nat.eqb_eq in All. destruct All as [[Start NoneLeft] Count].
  unfold matches in Match. destruct (action x) as [| |n eb k op| |]; try discriminate Count.
  clear Kind X. destruct (lf_at (lc_frame l)) as [| |a body j]; [exact (False_rect _ Match)|exact (False_rect _ Match)|].
  destruct Match as [[Eq At]|[Bad _]].
  2: { apply length_zero_iff_nil in NoneLeft. now rewrite NoneLeft in Bad. }
  split; [exact (eq_trans Eq Start)|]. destruct At as (b & pre & g & post & _ & _ & Align & Prefix & Pick & Pt & _).
  apply Nat.eqb_eq in Count. destruct (SelectDirect.call_source _ _ _ _ _ _ _ _ Align Prefix Pick Count)
    as (lead & i & trail & Src & _). rewrite Src in Pt. destruct lead; injection Pt as -> -> ->; repeat eexists.
Qed.
