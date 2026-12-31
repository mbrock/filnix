(** A recursive call can leave several copies of the same local on the
    stack. Each suspended [[frame]] keeps its own bytes and shadow slots.
    We reserve space for the next copy only after the callee checks the
    stack limit. On return the caller recovers its previous reservation. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64StaticUsesLines Located LocatedAllocation Gimso SelectRep SelectRuntime SelectLocalSpace.
From Backend Require SelectLocalInit SelectLocalHomes.
From Backend Require Import SelectLocalState SelectRetained.
Import ListNotations.
Local Open Scope Z_scope.

Lemma waiting_bytes w md K m ro u v cs ls : bytes v = bytes u -> metadata_kept w u v ->
  waiting_all w md K m ro u cs ls -> waiting_all w md K m ro v cs ls.
Proof.
  intros Same Meta. revert ls. induction cs as [|[lf pd] cs IH]; intros [|link ls] All; try contradiction; [exact I|].
  destruct All as [[Temps [Done Cases]] More]. split; [|now apply IH]. split.
  - intros pl rc Plan Ctx n p Class Need Skip Read d Slot. unfold word_at. rewrite Same.
    eapply home_change; [exact (Temps pl rc Plan Ctx n p Class Need Skip Read d Slot)|reflexivity|auto|auto|auto|exact Meta].
  - split; [exact Done|]. intro Nonempty.
    destruct (Cases Nonempty) as (Once & Unique & Out & Lo & Hi & Layout).
    split; [exact Once|]. split; [exact Unique|]. split; [exact Out|]. split; [exact Lo|]. split; [exact Hi|].
    intros pl rc Plan Ctx bp x n Member.
    destruct (Layout pl rc Plan Ctx x n Member) as (Test & b & obj & root & At & Installed & S & Homes).
    split; [exact Test|]. exists b,obj,root. split; [exact At|]. split.
    + unfold installed_at. now rewrite Same.
    + split; [exact S|]. intros i I. unfold word_at. rewrite Same.
      eapply home_change; [exact (Homes i I)|reflexivity|auto|auto|auto|exact Meta].
Qed.

Lemma full_cursor w l label ins j : lf_at (lc_frame l) = Exec label ins j ->
  done_at (lc_frame l) -> used_to w l = local_cursor (fst (local_space w)) (lc_callers l) + cost (lf_fn (lc_frame l)).
Proof.
  intros E [_ D]. unfold used_to,cost. cbn zeta. rewrite E in D |- *. rewrite D.
  destruct (local_objects _); cbn [budget]; lia.
Qed.

Definition linked_bp md f v link := forall pl rc, lower_function (module_symbols md) f = Some pl ->
  allocated_context (module_symbols md) f pl = Some rc ->
  rc_framed rc = true /\ get_reg S64 RBP v = link + cx_base (rc_cx rc).

Lemma suspend_local w md c l v K ro pd link label ins j :
  lf_at (lc_frame l) = Exec label ins j -> done_at (lc_frame l) ->
  linked_bp md (lf_fn (lc_frame l)) v link -> live w md c l v ->
  SelectLocalHomes.local_homes w md c l v K ro -> excludes_locals (lc_frame l) K ->
  waiting w md K (lc_mem l) ro v (lc_frame l,pd) link ->
  resting w md K (lc_mem l) ro v (local_cursor (fst (local_space w)) (lc_callers l)) (lc_frame l,pd) link.
Proof.
  intros E Done BP Live Homes Out Temps. split; [exact Temps|]. split; [exact Done|].
  cbn [fst]. intros Nonempty. destruct (Live Nonempty) as (_ & _ & Body).
  rewrite (full_cursor w l _ _ _ E Done),E in Body.
  destruct Done as [_ D]. rewrite E in D. rewrite D in Body.
  destruct Body as (Once & Unique & Low & _ & High & _ & Cases).
  split; [exact Once|]. split; [exact Unique|]. split; [exact Out|].
  split; [exact Low|]. split; [exact High|]. intros pl rc Plan Context x n Member.
  destruct (Cases pl rc Plan Context x n Member) as [Layout [b [At Installed]]].
  destruct (BP pl rc Plan Context) as [Framed Base]. split; [exact Layout|].
  destruct (SelectLocalInit.storage rc x) as [[obj root]|] eqn:S;
    [|unfold SelectLocalInit.layout_ok in Layout; rewrite S in Layout; discriminate].
  exists b,obj,root. split; [exact At|]. rewrite <- Base.
  split; [exact Installed|]. split; [reflexivity|]. exact (Homes pl rc Plan Context Framed x n b obj root Member At Layout S).
Qed.

Lemma resume_local w md c l v K ro pd link fr :
  (forall name pred, lf_at (lc_frame l) <> Enter name pred) -> lf_fn fr = lf_fn (lc_frame l) ->
  lf_locals fr = lf_locals (lc_frame l) -> done_at (lc_frame l) ->
  (local_objects (lf_fn (lc_frame l)) <> [] -> (lf_fn (lc_frame l) = call_function c \/ nested md) /\
    (lc_callers l <> [] -> nested_kind md (lf_fn (lc_frame l)))) ->
  linked_bp md (lf_fn (lc_frame l)) v link ->
  resting w md K (lc_mem l) ro v (local_cursor (fst (local_space w)) (lc_callers l)) (fr,pd) link ->
  live w md c l v /\ SelectLocalHomes.local_homes w md c l v K ro /\ excludes_locals (lc_frame l) K.
Proof.
  intros E Fn Ls Done Kind BP (_ & _ & Cases). cbn [fst] in Cases.
  unfold excludes_locals in Cases. rewrite Fn,Ls in Cases.
  split.
  - intros Nonempty. destruct (Kind Nonempty) as [Top Nested]. split; [exact Nested|]. split; [exact Top|].
    destruct Done as [_ D]. rewrite D.
    assert (Full : used_to w l = local_cursor (fst (local_space w)) (lc_callers l) + cost (lf_fn (lc_frame l))).
    { unfold used_to,cost. cbn zeta. destruct (lf_at (lc_frame l)) as [|q p|]; [|now elim (E q p)|];
        destruct (local_objects _) eqn:Obj; try contradiction; cbn [remaining budget] in D |- *; try rewrite D; cbn [budget]; lia. }
    rewrite Full.
    destruct (Cases Nonempty) as (Once & Unique & _ & Low & High & Layout).
    destruct (lf_at (lc_frame l)) as [|q p|]; [|now elim (E q p)|].
    all: split; [exact Once|]; split; [exact Unique|]; split; [exact Low|];
      split; [unfold cost; pose proof (budget_nonnegative (local_objects (lf_fn (lc_frame l)))); lia|];
      split; [exact High|]; split; [contradiction|]; intros pl rc Plan Context x n Member;
      destruct (Layout pl rc Plan Context x n Member) as [Test (b & obj & root & At & Installed & _)];
      split; [exact Test|]; exists b; split; [exact At|]; now rewrite (proj2 (BP pl rc Plan Context)).
  - split.
    + intros pl rc Plan Context Framed x n b obj root Member At Test S.
      destruct (Cases ltac:(intro Nil; rewrite Nil in Member; contradiction)) as (_ & _ & _ & _ & _ & Layout).
      destruct (Layout pl rc Plan Context x n Member) as [_ (b' & obj' & root' & At' & _ & S' & Homes)].
      rewrite At in At'. injection At' as <-. rewrite S in S'. injection S' as <- <-.
      rewrite (proj2 (BP pl rc Plan Context)). exact Homes.
    + intros x n b Member At. destruct (Cases ltac:(intro Nil; rewrite Nil in Member; contradiction)) as (_ & _ & Out & _).
      exact (Out x n b Member At).
Qed.

From Backend Require Import SelectReturn.

Lemma credit_after_check w md c s f cs v : entry_credit w md c s f cs ->
  (forall pl rc, lower_function (module_symbols md) f = Some pl ->
    allocated_context (module_symbols md) f pl = Some rc -> exit_area rc s v) ->
  body_credit w md c s f cs.
Proof.
  intros [Target Paid] Area Nested pl rc Plan Context. specialize (Paid Nested).
  specialize (Area pl rc Plan Context). pose proof (exit_nonneg _ _ _ Area) as Pos.
  pose proof (exit_limit _ _ _ Area) as Fit. unfold at_slot in Fit.
  destruct cs as [|saved rest].
  - cbn iota in Paid. lia.
  - specialize (Target ltac:(discriminate) pl rc Plan Context).
    assert (Bound : cost f <= depth rc).
    { unfold cost,local_target in *. destruct (local_objects f); [cbn [budget]; lia|now apply Z.leb_le]. }
    cbn iota in Paid. unfold stack_slack in *. lia.
Qed.

Lemma credit_at_call w md c s fr cs child g pd pl rc :
  body_credit w md c s (lf_fn fr) cs ->
  lower_function (module_symbols md) (lf_fn fr) = Some pl ->
  allocated_context (module_symbols md) (lf_fn fr) pl = Some rc ->
  stack child <= stack s - 8 - depth rc -> limit child = limit s ->
  (forall gp gc, lower_function (module_symbols md) g = Some gp ->
    allocated_context (module_symbols md) g gp = Some gc -> local_target g gc = true) ->
  entry_credit w md c child g ((fr,pd)::cs).
Proof.
  intros Paid Plan Context Down Same Target. split; [intros _; exact Target|].
  intro Nested. specialize (Paid Nested pl rc Plan Context). cbn [local_cursor]. lia.
Qed.

Lemma cursor_bounds a cs : a <= local_cursor a cs /\ local_cursor a cs mod 16 = a mod 16.
Proof.
  induction cs as [|[fr pd] cs IH]; cbn [local_cursor]; [lia|]. unfold cost.
  pose proof (budget_nonnegative (local_objects (lf_fn fr))). split; [lia|].
  assert (Aligned : forall xs, budget xs mod 16 = 0).
  { intros xs. induction xs as [|[x n] xs Step]; [reflexivity|]. cbn [budget].
    rewrite Z.add_mod by lia. rewrite Step,(proj2 (proj2 (stride_spec n))). reflexivity. }
  rewrite Z.add_mod by lia. rewrite Aligned,Z.add_0_r,Z.mod_mod by lia. exact (proj2 IH).
Qed.

From Backend Require SelectLifetime.
Lemma older_cells w md K m ro v cs outer s links ls :
  chain md outer cs s v links -> waiting_all w md K m ro v cs ls ->
  Forall (fun p => SelectLifetime.named (lf_fn (fst p)) (lf_locals (fst p))) cs ->
  forall b, In (Some b) (map snd (flat_map (fun p => lf_locals (fst p)) cs)) ->
    let p := local_cursor (fst (local_space w)) cs in
    addr b < p /\ exists e, e <= p /\ object_region b (m_regions m) = Some (mkRegion b e Stack Live).
Proof.
  intros Chain. revert ls. induction Chain as [v|lf pd cs parent before u pc v links pl rc sy f Chain IH Plan Context];
    intros ls Waiting Names b Member; [contradiction|].
  destruct ls as [|link tail]; [contradiction|]. destruct Waiting as [(_ & _ & Cases) More].
  inversion Names as [|? ? Named Others]; subst. cbn [flat_map fst] in Member. rewrite map_app,in_app_iff in Member.
  cbn [local_cursor]. destruct Member as [Here|There].
  - apply in_map_iff in Here as ([x value] & Eq & Found). cbn in Eq. subst value.
    destruct (Named x _ Found) as (n & Decl & At). cbn [fst] in Cases,Decl,At.
    destruct (Cases ltac:(intro Nil; rewrite Nil in Decl; contradiction)) as (_ & _ & _ & _ & _ & Layout).
    destruct (Layout pl rc Plan Context x n Decl) as [_ (base & obj & root & At' & Installed & _)].
    rewrite At in At'. injection At' as <-. destruct Installed as ([_ Below] & End & _ & Row & _).
    split; [exact Below|]. exists (addr b+n). now split.
  - destruct (IH tail More Others b There) as (Below & e & End & Row).
    pose proof (budget_nonnegative (local_objects (lf_fn lf))). unfold cost. split; [lia|]. exists e. split; [lia|exact Row].
Qed.
