(** Can a program still trust an earlier bounds check after the compiler
    reuses registers? We show that a [[renew]] reads the same pointers
    as before register allocation, even across block boundaries. *)

From Stdlib Require Import List ZArith Bool Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Validate Runtime
  Machine Evidence Walk Steps Identity Invariant Single Renew Persistence.
From Backend Require Import Located LocatedAllocation LocatedNeed Gimso SelectRep SelectDriver
  SelectTyped SelectLiveness LocatedEvidence LocatedRestrictions LocatedRegionSites LocatedRegionRun LocatedReplay.
From Backend Require SelectRuntime LocatedLive LocatedBindings.
Import ListNotations.

(** The validator sometimes takes two instructions at once. The second
    one can be an access, a touch or a raw call, never a reuse form. *)
Lemma paired_not_reuse s i rest live tail next a :
  checked_inst_rest s i rest live = Some (tail,next) -> rest = a :: tail -> ~ reuse_form a.
Proof.
  intros Step Eq Form.
  assert (NotRaw : raw_access a = None /\ (forall q, a <> Touch q) /\ (forall r p args, a <> RawCall r p args)).
  { destruct Form as [(? & ? & ? & ? & ? & ? & ? & ->) |
      [(? & ? & ? & ? & ? & ? & ? & ->) | (? & ? & ? & ? & ? & ? & ? & ? & ->)]];
      split; [reflexivity|split; discriminate|reflexivity|split; discriminate|reflexivity|split; discriminate]. }
  destruct NotRaw as (Raw & Touch & Call).
  destruct (pass_special i) eqn:Special.
  2: { rewrite checked_inst_rest_generic in Step by exact Special.
       destruct (generic_rest_shape _ _ _ _ _ _ Step) as [-> _].
       apply (f_equal (@length _)) in Eq. simpl in Eq. exact (Nat.neq_succ_diag_r _ Eq). }
  destruct (check_fact i) as [fa|] eqn:Fact.
  - destruct (Evidence.access_fact_some _ _ Fact) as [fb F].
    destruct (checked_inst_rest_check _ _ _ _ _ _ _ _ Fact F Step) as (access & E & Use & _).
    rewrite Eq in E. injection E as <-. destruct (proof_use_cases _ _ _ _ _ _ Use) as [U|U].
    + exact (Touch _ U).
    + unfold covered_access in U. rewrite Raw in U. discriminate.
  - destruct (pass_special_cases _ Special Fact) as [Local|Function].
    + destruct i; try discriminate Local. destruct k; try discriminate Local. destruct o; try discriminate Local.
      destruct args; try discriminate Local.
      destruct (checked_inst_rest_local_cov _ _ _ _ _ _ _ _ _ _ _ Step) as (access & E & Use & _).
      rewrite Eq in E. injection E as <-. unfold covered_access in Use. rewrite Raw in Use. discriminate.
    + destruct i; try discriminate Function. destruct k; try discriminate Function. destruct o; try discriminate Function.
      destruct (checked_inst_rest_function_rest _ _ _ _ _ _ _ Step) as (_ & r & args' & E).
      rewrite Eq in E. injection E as E. exact (Call _ _ _ E).
Qed.

Lemma walked_reuse s fuel xs live out k i rest : checked_insts s fuel xs live = Some out ->
  skipn k xs = i :: rest -> reuse_form i ->
  exists facts after, checked_inst_rest s i rest facts = Some after.
Proof.
  revert xs live k. induction fuel as [|fuel IH]; intros [|x xs] live k Walk At Form;
    try solve [rewrite skipn_nil in At; discriminate | discriminate Walk].
  cbn [checked_insts] in Walk. destruct (checked_inst_rest _ _ _ _) as [[tail next]|] eqn:Step; [|discriminate].
  destruct k as [|k]; [injection At as <- <-; eauto|]. cbn [skipn] in At.
  destruct (proj1 (pass_live_after _ _ _ _ _ _ Step)) as [->|(a & ->)].
  - exact (IH _ _ _ Walk At Form).
  - destruct k as [|k]; [injection At as <- <-; exfalso; eapply paired_not_reuse; eauto|].
    exact (IH _ _ k Walk At Form).
Qed.

(** A program may free an object between two checks. To test just one
    bound safely, the second check needs the freed object to have zero
    length. *)
Lemma ir_reuse md ge fr m l i rest j why : checked_module md -> running ge md m fr ->
  objects_fit (m_regions m) -> freed_empty (m_regions m) -> fr_doomed fr = None ->
  fr_at fr = Exec l (i::rest) j -> reuse_form i ->
  inst_step ge fr m i <> Some (IStop (Unchecked why)).
Proof.
  intros Valid [Shape [Bad|Scope]] Fit Empty Good At Form Stop; [contradiction|].
  destruct (shaped_exec _ _ _ _ _ Shape At) as (Member & Reach & b & k & B & Bound & Suffix & _).
  destruct (find_block_in _ _ _ B) as [Bin _].
  destruct (module_func _ _ Valid Member) as (Unique & _ & exits & Pass).
  destruct (pass_fold _ _ _ _ _ Pass Unique ltac:(reflexivity) _ Bin) as (entry & out & _ & _ & Walk).
  destruct (walked_reuse _ _ _ _ _ _ _ _ Walk (eq_sym Suffix) Form) as (live & after & Step).
  pose proof (point_site_exec _ _ _ _ j B Bound) as Site. rewrite <- Suffix, <- At in Site.
  destruct (skipn_cons _ _ _ _ _ (eq_sym Suffix)) as (N & _).
  destruct (reuse_shape _ _ _ _ _ Form Stop) as (q & o & args & -> & Op).
  destruct Op as [(lo & hi & r & al & a & p & -> & ->) |
    [(lo & hi & r & al & a & z & p & -> & ->) | (bd & lo & hi & r & al & a & p & -> & ->)]].
  - destruct a; try (unfold checked_inst_rest in Step; cbn beta iota zeta in Step; discriminate).
    eapply (renew_not_unchecked _ _ _ _ _ _ Valid Member Reach Scope Site); eassumption || reflexivity.
  - destruct a,z; try (unfold checked_inst_rest,hull_renewable in Step; cbn beta iota zeta in Step; discriminate).
    eapply (hull_renew_not_unchecked _ _ _ _ _ _ Valid Member Reach Scope Site); eassumption || reflexivity.
  - destruct a; try (unfold checked_inst_rest in Step; cbn beta iota zeta in Step; discriminate).
    eapply (half_not_unchecked _ _ _ _ _ _ Valid Member Reach Scope Site); eassumption || reflexivity.
Qed.

(** A module can pass validation without running the check pass if it
    has no checked instructions. The reuse instruction itself rules out
    that shortcut. *)
Lemma reuse_checked md f D b i rest j : validated md -> In (IFunc f) md ->
  LocatedLive.ready f D (Exec b (i::rest) j) -> reuse_form i -> checked_module md.
Proof.
  intros V Member Ready Form. split; [exact V|].
  inversion Ready as [| |blk k ins Found Reach Suffix Bound Scope]; subst.
  apply existsb_exists. exists (IFunc f). split; [exact Member|].
  apply existsb_exists. exists blk. split; [exact (proj1 (find_block_in _ _ _ Found))|].
  apply orb_true_iff. left. apply existsb_exists. exists i. split.
  - destruct (skipn_cons _ _ _ _ _ Suffix) as (N & _). now apply nth_error_In in N.
  - destruct Form as [(? & ? & ? & ? & ? & ? & ? & ->) |
      [(? & ? & ? & ? & ? & ? & ? & ->) | (? & ? & ? & ? & ? & ? & ? & ? & ->)]]; reflexivity.
Qed.

(** The allocated frame may omit dead bindings. The next instruction
    reads only live operands, so both frames compute the same failure. *)
Lemma located_reuse w md ge c l b i rest j :
  let fr := frame_of (layout_of md) (lc_frame l) in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  SelectRuntime.ready w md c -> reached md ge c l -> (checked_module md -> replay md ge c l) ->
  fr_doomed fr = None -> fr_at fr = Exec b (i::rest) j -> reuse_form i ->
  (forall why, inst_step ge fr (lc_mem l) i <> Some (IStop (Unchecked why))) /\
  (forall n, In n (inst_uses i) -> lookup n (fr_env fr) <> None).
Proof.
  intros fr V Plain Reads Env Ready Run Replay Good At Form.
  destruct (reached_ready _ _ _ _ _ V Plain Reads Env Ready Run) as [InFile [Names Site]].
  change (lf_at (lc_frame l) = Exec b (i::rest) j) in At. rewrite At in Site.
  pose proof (reuse_checked _ _ _ _ _ _ _ V InFile Site Form) as Valid.
  destruct (Replay Valid) as (Fit & Empty & Witness).
  destruct (Witness Valid) as (state & fuel & init & first & Start & Steps & Link & [Inv _] & _).
  pose proof (proj1 Env) as G. subst md.
  destruct (LocatedLive.observe needed _ ge _ _ (needed_layout _ V Plain Reads) V Link)
    as [((_ & _ & Doom & Point) & _ & Mem & _ & Equal) _].
  destruct (bindings_call w _ V ge c fuel init first Env Ready Start state Steps)
    as (_ & Member & Bound & D & Here & Present).
  assert (Pos : fr_at (c_frame state) = Exec b (i::rest) j) by (rewrite Point; exact At).
  assert (Agree : LocatedLive.agree (fun n => In n (inst_uses i)) (fr_env fr) (fr_env (c_frame state))).
  { intros n Use. apply Equal; [apply loses_same|]. rewrite <- Point, Pos. exact Use. }
  split.
  2: { intros n Use. rewrite (Agree n Use). apply Present.
       apply (LocatedLive.operands _ _ _ _ V Member Here n). rewrite Pos. exact Use. }
  intros why Stop. apply (ir_reuse _ _ _ _ _ _ _ _ why Valid Inv ltac:(now rewrite Mem)
    ltac:(now rewrite Mem) ltac:(rewrite Doom; exact Good) Pos Form).
  destruct (reuse_shape _ _ _ _ _ Form Stop) as (q & op & args & -> & Kind).
  assert (Normal : special_let op = false).
  { destruct Kind as [(? & ? & ? & ? & ? & ? & -> & _) |
      [(? & ? & ? & ? & ? & ? & ? & -> & _) | (? & ? & ? & ? & ? & ? & ? & -> & _)]]; reflexivity. }
  rewrite (inst_step_let _ _ _ _ _ _ _ Normal) in Stop.
  rewrite (inst_step_let _ _ _ _ _ _ _ Normal), Mem.
  destruct (op_arg_classes op A) as [ks|]; [|discriminate].
  cbv beta iota zeta in Stop |- *. rewrite (LocatedLive.vector ge _ _ args Agree ks) in Stop.
  cases Stop; try discriminate; unfold bind_res in Stop; cases Stop; try discriminate; exact Stop.
Qed.

Lemma equal_cap a b : cap_eqb a b = true -> a = b.
Proof.
  destruct a,b; try discriminate; try reflexivity; intro E; f_equal;
    first [now apply Z.eqb_eq | now apply term_eqb_eq].
Qed.

(** The IR reports an alias failure if an earlier check produced a
    different capability. We know that the operands exist, so a missing
    value cannot hide this failure. *)
Theorem current_reuse w md ge c l : validated md -> plain_module md -> no_dropped_reads md ->
  program_environment md ge -> (SelectRuntime.ready w md c -> reached md ge c l ->
    checked_module md -> replay md ge c l) -> reuse_evidence_at w md ge c l.
Proof.
  intros V Plain Reads Env Replay b rest j q op ns p ptr fr i Ready Run Good At Shape Input.
  destruct (located_reuse w md ge c l b i rest j V Plain Reads Env Ready Run (Replay Ready Run)
    Good At (selected_reuse q op ns p ltac:(destruct op; exact Shape))) as [Safe Defined].
  split; [exact Safe|]. specialize (Safe Alias). fold fr in Defined, Safe. subst i.
  destruct op; try contradiction; destruct ns as [|n [|h [|k tail]]]; try contradiction.
  all: destruct (lookup n (fr_env fr)) as [x|] eqn:X;
    [|exfalso; exact (Defined n (or_introl eq_refl) X)].
  all: try (destruct (lookup h (fr_env fr)) as [y|] eqn:Y;
    [|exfalso; exact (Defined h (or_intror (or_introl eq_refl)) Y)]).
  all: cbn [map app inst_step op_arg_classes map2_option value_x] in Safe;
    rewrite X, ?Y, Input in Safe; destruct x; try destruct y;
    cbn [word_at_class op_res op_res_int] in Safe; try (exfalso; apply Safe; reflexivity).
  all: repeat match type of Safe with context [cap_eqb ?a ?b] =>
    destruct (cap_eqb a b) eqn:?; cbn [andb] in Safe; try (exfalso; apply Safe; reflexivity) end.
  all: repeat apply Forall_cons; try apply Forall_nil.
  all: eexists; split; [eassumption|apply equal_cap; assumption].
Qed.

Theorem replay_reuse w md ge : validated md -> plain_module md -> no_dropped_reads md ->
  program_environment md ge -> (forall c l, SelectRuntime.ready w md c -> reached md ge c l ->
    checked_module md -> replay md ge c l) -> reuse_evidence w md ge.
Proof.
  intros V Plain Reads Env Replay c l. exact (current_reuse _ _ _ _ _ V Plain Reads Env (Replay c l)).
Qed.

(** When no instruction changes the region table, we can recover the
    bounds at any point directly from the caller. *)
Lemma fixed_replay w family md ge : validated md -> SelectDriver.covered family md ->
  program_environment md ge -> (forall x, family md x = true -> restricted md x) ->
  forall c l, SelectRuntime.ready w md c -> reached md ge c l -> checked_module md -> replay md ge c l.
Proof.
  intros V (Plain & Reads & All) Env Restrict.
  intros c l Ready Run Valid. pose proof (restricted_sites _ _ All Restrict) as Fixed.
  destruct (reached_live _ _ _ _ _ V (needed_layout md V Plain Reads) Env Ready Run)
    as (state & Link & _ & fuel & init & first & Start & Steps).
  pose proof Start as (initial & st & Frame & _ & -> & _).
  destruct (SelectRuntime.ready_file _ _ _ Ready) as [[M _] _].
  destruct (SelectRuntime.initial_regions _ _ _ Ready) as [Fit Empty].
  destruct (fixed_run _ _ _ _ (proj1 Env) Valid Fixed Steps
    (conj (enter_plain _ _ (call_arguments c,call_arguments c) initial Fixed M Frame) (Forall_nil _))
    (InterpSingle.start_sinv _ _ _ _ _ _ _ Valid M Frame)
    (InterpPersistence.start_inv _ _ _ _ _ _ _ 0%Z Valid M Frame) Fit) as (_ & Inv & Facts & Same).
  assert (Mem : c_mem state = lc_mem l) by (inversion Link; reflexivity).
  rewrite Mem in Same. split; [now rewrite Same|]. split; [now rewrite Same|].
  intros _. eexists state,fuel,_,first. split; [exact Start|]. auto.
Qed.

Corollary selection_reuse w family md ge : validated md -> SelectDriver.covered family md ->
  program_environment md ge -> (forall x, family md x = true -> restricted md x) ->
  reuse_evidence w md ge.
Proof.
  intros V Covered Env Restrict. exact (replay_reuse w md ge V (proj1 Covered) (proj1 (proj2 Covered))
    Env (fixed_replay w family md ge V Covered Env Restrict)).
Qed.
