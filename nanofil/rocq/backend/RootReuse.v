(** The public arguments of an adapter determine the types of all
    later operands. These types and the IR replay justify a [[renew]]
    even when the private entry uses a different calling convention. *)
From Stdlib Require Import List ZArith Bool Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Validate Runtime
  Machine Evidence Walk Steps Identity Invariant Single Renew Persistence.
From Backend Require Import Located LocatedAllocation LocatedNeed Gimso SelectRep SelectDriver
  SelectTyped SelectLiveness LocatedEvidence LocatedReplay.
From Backend Require SelectRuntime LocatedLive LocatedBindings.
Import ListNotations.

From Backend Require Import LocatedReuse.
Definition reuse_evidence_at md ge l := forall b rest j q op ns p ptr,
  let fr := frame_of (layout_of md) (lc_frame l) in
  let i := Let q A op (map Tmp ns ++ [Tmp p]) in
  fr_doomed fr = None -> fr_at fr = Exec b (i :: rest) j ->
  (match op, ns with
   | Renew _ _ _ _, [_] | HalfCheck _ _ _ _ _, [_] | RenewHull _ _ _ _, [_;_] => True
   | _, _ => False end) ->
  lookup p (fr_env fr) = Some (WPtr ptr) ->
  (forall why, inst_step ge fr (lc_mem l) i <> Some (IStop (Unchecked why))) /\
  Forall (fun n => exists prev, lookup n (fr_env fr) = Some (WPtr prev) /\ ptr_cap prev = ptr_cap ptr) ns.
(** The allocated frame may omit dead bindings. The next instruction
    reads only live operands, so both frames compute the same failure. *)
Lemma located_reuse md ge l b i rest j :
  let fr := frame_of (layout_of md) (lc_frame l) in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  body_history md l -> objects_fit (m_regions (lc_mem l)) -> freed_empty (m_regions (lc_mem l)) ->
  (checked_module md -> exists state, LocatedLive.invariant needed (layout_of md) md state l /\
    OpenReplay.justified ge md state /\ LocatedBindings.state_form md state) ->
  fr_doomed fr = None -> fr_at fr = Exec b (i::rest) j -> reuse_form i ->
  (forall why, inst_step ge fr (lc_mem l) i <> Some (IStop (Unchecked why))) /\
  (forall n, In n (inst_uses i) -> lookup n (fr_env fr) <> None).
Proof.
  intros fr V Plain Reads Env (x & L & _) Fit Empty Replay Good At Form.
  assert (Site0 : In (IFunc (lf_fn (lc_frame l))) md /\ exists D, LocatedLive.ready (lf_fn (lc_frame l)) D (lf_at (lc_frame l))).
  { inversion L; subst. split; [assumption|eexists; eassumption]. }
  destruct Site0 as [InFile [Names Site]].
  change (lf_at (lc_frame l) = Exec b (i::rest) j) in At. rewrite At in Site.
  pose proof (reuse_checked _ _ _ _ _ _ _ V InFile Site Form) as Valid.
  destruct (Replay Valid) as (state & Link & ([Inv _] & _) & _ & Member & Bound & D & Here & Present).
  pose proof (proj1 Env) as G. subst md.
  destruct (LocatedLive.observe needed _ ge _ _ (needed_layout _ V Plain Reads) V Link)
    as [((_ & _ & Doom & Point) & _ & Mem & _ & Equal) _].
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
(** The IR reports an alias failure if an earlier check produced a
    different capability. We know that the operands exist, so a missing
    value cannot hide this failure. *)
Theorem current_reuse md ge l : validated md -> plain_module md -> no_dropped_reads md ->
  program_environment md ge -> body_history md l -> objects_fit (m_regions (lc_mem l)) -> freed_empty (m_regions (lc_mem l)) ->
  (checked_module md -> exists state, LocatedLive.invariant needed (layout_of md) md state l /\
    OpenReplay.justified ge md state /\ LocatedBindings.state_form md state) -> reuse_evidence_at md ge l.
Proof.
  intros V Plain Reads Env Past Fit Empty Replay b rest j q op ns p ptr fr i Good At Shape Input.
  destruct (located_reuse md ge l b i rest j V Plain Reads Env Past Fit Empty Replay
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
