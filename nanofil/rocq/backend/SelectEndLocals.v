(** When a function returns, each local object lies in its own frame.
    We use the layout of that frame to show that the return can free
    each local without disturbing any object that the caller keeps. *)

From Stdlib Require Import List ZArith Lia Bool.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Abi Regs Amd64StaticUsesLines Amd64Procedure Located LocatedAllocation
  SelectTerms SelectCopy SelectRuntime SelectRetained SelectLiveness SelectLocalInit SelectLocalState SelectLifetime SelectReleaseLocals.
From Backend Require SelectInv.
Import ListNotations.
Local Open Scope Z_scope.

Lemma end_locals w md ge c f st ls cs b xs j m fuel u pl rc K :
  let l := at_inst f st ls cs b xs j m fuel in
  SelectInv.program_ok md ge -> ready w md c -> reached md ge c l ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  (local_objects f = [] -> ls = []) ->
  SelectLocalState.live w md c l u -> excludes_locals (lc_frame l) K ->
  (forall x a, In (x,Some a) ls -> ~ K a) /\
  forall v, represents_memory w v m -> exists t,
    invalidate_locals ls m = Some t /\ represents_memory w v t /\ released_locals K m t.
Proof.
  intros l (V & Plain & Reads & Env) Ready Path Plan Ctx Empty State Out.
  destruct (local_objects f) eqn:Objs.
  - rewrite (Empty eq_refl). split; [intros x a H; contradiction|].
    intros v Rep. exists m. split; [reflexivity|]. split; [exact Rep|constructor; auto].
  - assert (Nonempty : local_objects f <> []) by (rewrite Objs; discriminate).
    destruct (State Nonempty) as (_ & Entry & _ & Unique & _ & Installed).
    change (f = call_function c) in Entry.
    pose proof (reached_names _ _ _ _ _ V Plain Reads Env Ready Path) as Bindings.
    pose proof (proj1 Bindings) as Names.
    assert (Away : forall x a, In (x,Some a) ls -> ~ K a).
    { intros x a H. destruct (Names _ _ H) as (n & Member & Found). exact (Out _ _ _ Member Found). }
    assert (Objects : forall x a, In (x,Some a) ls -> fst (local_space w) <= addr a < snd (local_space w) /\
      exists e, addr a <= e <= snd (local_space w) /\ object_region a (m_regions m) = Some (mkRegion a e Stack Live)).
    { intros x a H. destruct (Names _ _ H) as (n & Member & Found).
      destruct (Installed _ _ Plan Ctx _ _ Member) as [Layout Known].
      destruct (existsb _ _) eqn:Later in Known; [destruct Known; congruence|].
      destruct Known as (d & Lookup & Bound & End & _ & Region & _). rewrite Found in Lookup. injection Lookup as <-.
      split; [exact Bound|]. exists (addr a+n). split; [|exact Region].
      unfold layout_ok in Layout. destruct (storage _ _) as [[obj root]|]; [|discriminate].
      repeat rewrite andb_true_iff in Layout. assert ((0 <=? n) = true) by tauto. apply Z.leb_le in H0. lia. }
    split; [exact Away|]. intros v Rep. refine (release_all w v K ls m Rep _ _ _).
    + rewrite Entry in Nonempty. exact (local_stable _ _ _ (initial_locals _ _ _ Ready) (or_introl Nonempty) v).
    + refine (installed_distinct f ls _ Bindings Unique _). intros x a H.
      destruct (Objects _ _ H) as (_ & e & _ & At). eexists. split; [exact At|now split].
    + intros x a H. exact (conj (Away _ _ H) (Objects _ _ H)).
Qed.
