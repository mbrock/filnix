(** When a function returns, each local object lies in its own frame.
    We use the layout of that frame to show that the return can free
    each local without disturbing any object that the caller keeps. *)

From Stdlib Require Import List ZArith Lia Bool.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import SelectFootprint Abi Regs Amd64StaticUsesLines Amd64Procedure Located LocatedAllocation
  SelectTerms SelectCopy SelectRuntime SelectRetained SelectLiveness SelectLocalInit SelectLocalState SelectLifetime SelectReleaseLocals.
From Backend Require SelectInv SelectLocalFrame.
Import ListNotations.
Local Open Scope Z_scope.

Definition returned_rows w cs m t := spares_hidden w m t /\ Runtime.region_step m t /\
  forall d, addr d < local_cursor (fst (local_space w)) cs ->
    object_region d (m_regions t) = object_region d (m_regions m).

Lemma end_bound_locals w md c f st ls cs b xs j m fuel u pl rc K :
  let l := at_inst f st ls cs b xs j m fuel in
  ready w md c -> bindings_ok (lf_fn (lc_frame l)) (lf_locals (lc_frame l)) ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  (local_objects f = [] -> ls = []) ->
  SelectLocalState.live w md c l u -> excludes_locals (lc_frame l) K ->
  ((forall x a, In (x,Some a) ls -> ~ K a) /\
    forall t, invalidate_locals ls m = Some t -> returned_rows w cs m t) /\
  forall v, represents_memory w v m -> exists t,
    invalidate_locals ls m = Some t /\ represents_memory w v t /\ released_locals K m t.
Proof.
  intros l Ready Bindings Plan Ctx Empty State Out.
  destruct (local_objects f) eqn:Objs.
  - rewrite (Empty eq_refl). split.
    { split; [intros x a H; contradiction|]. intros t [= <-]. split; [intros d D; reflexivity|].
      split; [exact (proj1 (Machine.invalidate_locals_kept [] m m eq_refl))|intros; reflexivity]. }
    intros v Rep. exists m. split; [reflexivity|]. split; [exact Rep|constructor; auto].
  - assert (Nonempty : local_objects f <> []) by (rewrite Objs; discriminate).
    destruct (State Nonempty) as (_ & Entry & _ & [Unique Separate] & Low & Span & High & _ & Installed).
    change (f = call_function c \/ nested md) in Entry.
    pose proof (proj1 Bindings) as Names.
    assert (Away : forall x a, In (x,Some a) ls -> ~ K a).
    { intros x a H. destruct (Names _ _ H) as (n & Member & Found). exact (Out _ _ _ Member Found). }
    assert (Objects : forall x a, In (x,Some a) ls -> fst (local_space w) <= addr a < snd (local_space w) /\
      exists e, addr a <= e <= snd (local_space w) /\ object_region a (m_regions m) = Some (mkRegion a e Stack Live)).
    { intros x a H. destruct (Names _ _ H) as (n & Member & Found).
      destruct (Installed _ _ Plan Ctx _ _ Member) as [Layout Known].
      destruct (existsb _ _) eqn:Later in Known; [destruct Known; congruence|].
      destruct Known as (d & Lookup & Bound & End & _ & Region & _). rewrite Found in Lookup. injection Lookup as <-.
      cbn [fst snd] in Bound,End. split; [lia|]. exists (addr a+n). split; [|exact Region].
      unfold layout_ok in Layout. destruct (storage _ _) as [[obj root]|]; [|discriminate].
      repeat rewrite andb_true_iff in Layout. assert ((0 <=? n) = true) by tauto. apply Z.leb_le in H0. lia. }
    split.
    { split; [exact Away|]. intros t Pop. split; [|split; [exact (proj1 (Machine.invalidate_locals_kept _ _ _ Pop))|]].
      all: intros d D; refine (proj1 (SelectLocalFrame.return_other ls d m t _ Pop));
        intro Hit; apply in_map_iff in Hit; destruct Hit as ([x opt] & Eq & Member); cbn in Eq; subst opt;
        destruct (Names _ _ Member) as (n & Decl & Found).
      - exact (Separate x n d Decl Found D).
      - destruct (Installed _ _ Plan Ctx _ _ Decl) as [_ Known].
        destruct (existsb _ _) in Known; [destruct Known; congruence|].
        destruct Known as (a & At & [Lower _] & _). rewrite Found in At. injection At as <-.
        exact (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ D Lower)). }
    intros v Rep. refine (release_all w v K ls m Rep _ _ _).
    + apply (local_stable _ _ _ (initial_locals _ _ _ Ready)); destruct Entry as [->|Nested]; auto.
    + refine (installed_distinct f ls _ Bindings Unique _). intros x a H.
      destruct (Objects _ _ H) as (_ & e & _ & At). eexists. split; [exact At|now split].
    + intros x a H. exact (conj (Away _ _ H) (Objects _ _ H)).
Qed.

Lemma end_locals w md ge c f st ls cs b xs j m fuel u pl rc K :
  let l := at_inst f st ls cs b xs j m fuel in
  SelectInv.program_ok md ge -> ready w md c -> reached md ge c l ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  (local_objects f = [] -> ls = []) ->
  SelectLocalState.live w md c l u -> excludes_locals (lc_frame l) K ->
  ((forall x a, In (x,Some a) ls -> ~ K a) /\
    forall t, invalidate_locals ls m = Some t -> returned_rows w cs m t) /\
  forall v, represents_memory w v m -> exists t,
    invalidate_locals ls m = Some t /\ represents_memory w v t /\ released_locals K m t.
Proof.
  intros l (V & Plain & Reads & Env) Ready Path.
  exact (end_bound_locals w md c f st ls cs b xs j m fuel u pl rc K Ready
    (reached_names _ _ _ _ _ V Plain Reads Env Ready Path)).
Qed.
