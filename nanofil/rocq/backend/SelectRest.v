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
    destruct (Layout pl rc Plan Ctx x n Member) as [Test Case]. split; [exact Test|].
    destruct (existsb _ _).
    { unfold uninstalled_at in *. now rewrite Same. }
    destruct Case as (b & obj & root & At & Installed & S & Homes).
    exists b,obj,root. split; [exact At|]. split.
    + unfold installed_at. now rewrite Same.
    + split; [exact S|]. intros i I. unfold word_at. rewrite Same.
      eapply home_change; [exact (Homes i I)|reflexivity|auto|auto|auto|exact Meta].
Qed.

Definition linked_bp md f v link := forall pl rc, lower_function (module_symbols md) f = Some pl ->
  allocated_context (module_symbols md) f pl = Some rc ->
  rc_framed rc = true /\ get_reg S64 RBP v = link + cx_base (rc_cx rc).

Lemma resume_local w md c l v K ro pd link fr :
  (forall name pred, lf_at (lc_frame l) <> Enter name pred) -> lf_fn fr = lf_fn (lc_frame l) ->
  lf_locals fr = lf_locals (lc_frame l) -> lf_at fr = lf_at (lc_frame l) ->
  (local_objects (lf_fn fr) <> [] -> remaining (lf_at fr) <> [] ->
    room (used_end (local_cursor (fst (local_space w)) (lc_callers l)) fr,snd (local_space w))
      (lc_mem l) (budget (remaining (lf_at fr)))) ->
  (local_objects (lf_fn (lc_frame l)) <> [] -> (lf_fn (lc_frame l) = call_function c \/ nested md) /\
    (lc_callers l <> [] -> nested_kind md (lf_fn (lc_frame l)))) ->
  linked_bp md (lf_fn (lc_frame l)) v link ->
  resting w md K (lc_mem l) ro v (local_cursor (fst (local_space w)) (lc_callers l)) (fr,pd) link ->
  live w md c l v /\ SelectLocalHomes.local_homes w md c l v K ro /\ excludes_locals (lc_frame l) K.
Proof.
  intros E Fn Ls Point Future Kind BP (_ & [_ Span] & Cases). cbn [fst] in Span,Cases.
  unfold excludes_locals,used_end in *. rewrite Fn,Ls,Point in Cases. rewrite Fn,Point in Span,Future.
  split.
  - intros Nonempty. destruct (Kind Nonempty) as [Top Nested]. split; [exact Nested|]. split; [exact Top|].
    assert (Used : used_to w l = local_cursor (fst (local_space w)) (lc_callers l) + cost (lf_fn (lc_frame l)) -
        budget (remaining (lf_at (lc_frame l)))).
    { unfold used_to,cost. cbn zeta. destruct (lf_at (lc_frame l)) as [|q p|]; [|now elim (E q p)|];
        destruct (local_objects _); [contradiction|reflexivity|contradiction|reflexivity]. }
    rewrite Used. specialize (Span Nonempty). specialize (Future Nonempty).
    destruct (Cases Nonempty) as (Once & Unique & _ & Low & High & Layout).
    pose proof (budget_nonnegative (remaining (lf_at (lc_frame l)))).
    destruct (lf_at (lc_frame l)) as [|q p|]; [|now elim (E q p)|].
    all: split; [exact Once|]; split; [exact Unique|]; split; [exact Low|];
      split; [lia|]; split; [exact High|]; split; [exact Future|]; intros pl rc Plan Context x n Member;
      destruct (Layout pl rc Plan Context x n Member) as [Test Case];
      split; [exact Test|]; rewrite (proj2 (BP pl rc Plan Context)); destruct (existsb _ _); [exact Case|];
      destruct Case as (b & obj & root & At & Installed & _); exists b; now split.
  - split.
    + intros pl rc Plan Context Framed x n b obj root Member At Test S.
      destruct (Cases ltac:(intro Nil; rewrite Nil in Member; contradiction)) as (_ & _ & _ & _ & _ & Layout).
      destruct (Layout pl rc Plan Context x n Member) as [_ Case].
      destruct (existsb _ _) in Case; [rewrite At in Case; discriminate (proj1 Case)|].
      destruct Case as (b' & obj' & root' & At' & _ & S' & Homes).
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
    destruct (Layout pl rc Plan Context x n Decl) as [_ Case].
    destruct (existsb _ _) in Case; [rewrite At in Case; discriminate (proj1 Case)|].
    destruct Case as (base & obj & root & At' & Installed & _).
    rewrite At in At'. injection At' as <-. destruct Installed as ([_ Below] & End & _ & Row & _).
    cbn [fst snd] in Below,End. unfold used_end in Below,End.
    pose proof (budget_nonnegative (remaining (lf_at lf))).
    split; [lia|]. exists (addr b+n). split; [lia|exact Row].
  - destruct (IH tail More Others b There) as (Below & e & End & Row).
    pose proof (budget_nonnegative (local_objects (lf_fn lf))). unfold cost. split; [lia|]. exists e. split; [lia|exact Row].
Qed.

From Backend Require SelectBank.

(** A caller that has more objects to declare saves the names that can
    occupy the arena and the limit it paid for before making the call.
    These facts do not depend on the callee's memory. *)
Definition saved_at md c fr cs := empty_ok fr /\
  (local_objects (lf_fn fr) <> [] -> remaining (lf_at fr) <> [] ->
    nested md /\ SelectLifetime.named (lf_fn fr) (lf_locals fr) /\
    Forall (fun p => SelectLifetime.named (lf_fn (fst p)) (lf_locals (fst p))) cs /\
    forall low, local_cursor low cs + cost (lf_fn fr) <= low + local_credit c).

Lemma complete md c fr cs : done_at fr -> saved_at md c fr cs.
Proof. intros [Empty Done]. split; [exact Empty|intros _ Later; contradiction]. Qed.

Lemma extend_credit md c d fr cs : local_credit c <= local_credit d -> saved_at md c fr cs -> saved_at md d fr cs.
Proof.
  intros More [Empty Saved]. split; [exact Empty|]. intros Has Later.
  destruct (Saved Has Later) as (Nest & Named & Names & Paid).
  split; [exact Nest|]. split; [exact Named|]. split; [exact Names|]. intro low. specialize (Paid low). lia.
Qed.

Lemma save_credit w md c s fr cs pl rc : empty_ok fr -> nested md ->
  SelectLifetime.named (lf_fn fr) (lf_locals fr) ->
  Forall (fun p => SelectLifetime.named (lf_fn (fst p)) (lf_locals (fst p))) cs ->
  body_credit w md c s (lf_fn fr) cs -> lower_function (module_symbols md) (lf_fn fr) = Some pl ->
  allocated_context (module_symbols md) (lf_fn fr) pl = Some rc -> saved_at md c fr cs.
Proof.
  intros Empty Nest Named Names Paid P C. split; [exact Empty|]. intros _ _.
  split; [exact Nest|]. split; [exact Named|]. split; [exact Names|]. intro low.
  specialize (Paid Nest pl rc P C). unfold paid_end in Paid.
  assert (Offset : local_cursor low cs - low = local_cursor (fst (local_space w)) cs - fst (local_space w)).
  { clear -low. induction cs as [|[lf pd] cs IH]; cbn [local_cursor]; lia. }
  lia.
Qed.

(** Once the child has released its objects, the bank permits only the
    surviving locals to occupy reserved addresses. They all end before
    the next declaration, including objects with empty payloads. *)
Lemma resume_room w md c K m ro v fr pd cs outer s links ls link pl rc :
  let p := local_cursor (fst (local_space w)) cs in
  local_requirements w md c -> saved_at md c fr cs ->
  SelectBank.base_spare w c (lf_locals fr ++ flat_map (fun z => lf_locals (fst z)) cs) m ->
  chain md outer ((fr,pd)::cs) s v links -> waiting_all w md K m ro v ((fr,pd)::cs) (link::ls) ->
  lower_function (module_symbols md) (lf_fn fr) = Some pl -> allocated_context (module_symbols md) (lf_fn fr) pl = Some rc ->
  local_objects (lf_fn fr) <> [] -> remaining (lf_at fr) <> [] ->
  room (used_end p fr,snd (local_space w)) m (budget (remaining (lf_at fr))).
Proof.
  intros p Init [_ Saved] Bank Chain [[_ [[_ Span] Cases]] More] Plan Ctx Has Pending.
  destruct (Saved Has Pending) as (Nest & Named & Names & Paid). specialize (Paid (fst (local_space w))). fold p in Paid.
  specialize (Span Has). cbn [fst] in Span,Cases. destruct (Cases Has) as (_ & _ & _ & Low & _ & All).
  fold p in Low,Span,All.
  pose proof (budget_nonnegative (local_objects (call_function c))).
  destruct (Bank (local_high _ _ _ Init Nest) (local_stable _ _ _ Init (or_intror Nest)) (local_credit c)
    ltac:(unfold local_credit; lia) (nested_room _ _ _ Init Nest)) as (Pos & Align & End & Top & Clear).
  assert (Bound : used_end p fr + budget (remaining (lf_at fr)) <= fst (local_space w) + local_credit c)
    by (unfold used_end; lia).
  split; [lia|]. split.
  { assert (Aligned : forall xs, budget xs mod 16 = 0).
    { intros xs. induction xs as [|[x n] xs IH]; [reflexivity|]. cbn [budget].
      rewrite Z.add_mod by lia. rewrite IH,(proj2 (proj2 (stride_spec n))). reflexivity. }
    unfold used_end,p,cost. rewrite Zminus_mod,Zplus_mod,(proj2 (cursor_bounds _ _)),Align,!Aligned. reflexivity. }
  split; [lia|]. split; [exact Top|]. intros x X i r Found Life.
  destruct (Clear x ltac:(lia) i r Found Life) as [Member|Out]; [|exact Out].
  rewrite map_app,in_app_iff in Member. destruct Member as [Here|There].
  - apply in_map_iff in Here as ([y value] & Eq & InY). cbn in Eq. subst value.
    destruct (Named _ _ InY) as (n & Decl & Get).
    destruct (All pl rc Plan Ctx y n Decl) as [_ Case].
    destruct (existsb _ _) in Case; [rewrite Get in Case; discriminate (proj1 Case)|].
    destruct Case as (b & obj & root & At & ([_ Below] & Limit & _ & Row & _) & _).
    rewrite Get in At. injection At as <-. rewrite Row in Found. injection Found as <-.
    right. cbn [fst snd r_end] in *. lia.
  - assert (Tail : exists parent tail, chain md outer cs parent v tail) by (inversion Chain; subst; eauto).
    destruct Tail as (parent & tail & Prev).
    destruct (older_cells _ _ _ _ _ _ _ _ _ _ _ Prev More Names i There) as [Below [e [Limit Row]]].
    rewrite Row in Found. injection Found as <-. right. cbn [r_end]. fold p in Below,Limit. lia.
Qed.
