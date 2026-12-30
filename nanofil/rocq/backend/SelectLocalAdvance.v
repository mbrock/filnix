(** Once a function publishes a local in its [[frame]], the next instruction sees
    its new base address. The remaining declarations still have room
    in the reservation, and no later declaration can reuse the name. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Validate Dominance.
From Backend Require Import Plan Abi Layout Regs Amd64Word Amd64Machine Amd64Memory Amd64StaticUsesLines Located Gimso SelectCopy SelectRep
  SelectLocalFrame SelectLocalState SelectLocalInit SelectLocalPrefix SelectLocalZero
  SelectLocalApart SelectLocalSpace.
From Backend Require SelectRuntime.
Import ListNotations.
Local Open Scope Z_scope.


Lemma advance w md c f pl rc st locals cs b ins rest j m fuel s u v x n base obj root :
  let space := SelectRuntime.local_space w in
  let next := allocated m (local_req n) base in
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  live w md c (at_inst f st locals cs b ins j m fuel) u ->
  get_reg S64 RBP u = stack s - 8 -> get_reg S64 RBP v = stack s - 8 ->
  declarations ins = (x,n)::declarations rest ->
  existsb (fun p => name_eqb x (fst p)) (declarations rest) = false ->
  layout_ok f pl rc x n = true -> storage rc x = Some (obj,root) ->
  ~ SelectRuntime.hidden (SelectRuntime.registered_frame w) (new_id m base) ->
  fresh m (local_req n) base -> base = used_to w (at_inst f st locals cs b ins j m fuel) ->
  room (base+stride n,snd space) next (budget (declarations rest)) ->
  (forall a, ~ occupies s obj root a -> bytes v a = bytes u a) ->
  installed space rc s v next x n (new_id m base) ->
  live w md c (at_inst f st (put x (Some (new_id m base)) locals) cs b rest j next fuel) v.
Proof.
  intros space next Plan Context Live Before After Decl Last Test X NotHidden Fresh Start Room Keep New.
  unfold live in *. rewrite Before in Live. rewrite After.
  intro Objects. change (local_objects f <> []) in Objects. destruct (Live Objects) as (Kind & Fn & Once & [Unique Separate] & Low & Span & High & _ & All).
  rewrite <- Start in Span,All. cbn [at_inst lc_callers] in Span.
  assert (End : used_to w (at_inst f st (put x (Some (new_id m base)) locals) cs b rest j next fuel) = base + stride n).
  { rewrite Start at 2. cbn [used_to at_inst lc_frame lf_at lf_fn lc_callers remaining].
    rewrite Decl. destruct (local_objects f); [contradiction|]. cbn [budget]. lia. }
  rewrite End. cbn [at_inst lc_frame lc_callers lc_mem lf_fn lf_at lf_locals remaining] in *.
  pose proof (stride_spec n) as Stride.
  split; [exact Kind|]. split; [exact Fn|]. split; [exact Once|]. split.
  { split.
    2: { intros y k d Y. rewrite lookup_put_name. destruct (name_eqb y x).
         - intros [= <-]. exact NotHidden.
         - exact (Separate y k d Y). }
    assert (Absent : forall y k, In (y,k) (local_objects f) -> lookup y locals <> Some (Some (new_id m base))).
    { intros y k Member At. destruct (All pl rc Plan Context y k Member) as [_ Prior].
      destruct (existsb _ (declarations ins)); [destruct Prior; congruence|].
      destruct Prior as (p & Eq & _ & _ & _ & Region & _). rewrite At in Eq. injection Eq as <-.
      pose proof (unused_id m base). congruence. }
    intros y k z h p Y Z. rewrite !lookup_put_name. destruct (name_eqb y x) eqn:A, (name_eqb z x) eqn:B.
    - apply name_eqb_true in A,B. congruence.
    - specialize (Absent _ _ Z). congruence.
    - specialize (Absent _ _ Y). congruence.
    - exact (Unique _ _ _ _ _ Y Z). }
  split; [exact Low|]. split.
  { unfold used_to in Start. cbn [at_inst lc_frame lf_fn lc_callers lf_at remaining] in Start.
    rewrite Decl in Start. unfold cost in *. destruct (local_objects f); [contradiction|].
    pose proof (budget_nonnegative (declarations rest)). cbn [budget] in *. lia. }
  split; [exact High|]. split.
  - intros _. exact Room.
  - intros pl' rc' P C y size Member. rewrite Plan in P. injection P as <-. rewrite Context in C. injection C as <-.
    destruct (All pl rc Plan Context y size Member) as [Layout Prior]. split; [exact Layout|].
    rewrite Decl in Prior. cbn [existsb fst] in Prior.
    destruct (name_eqb y x) eqn:Eq.
    + apply name_eqb_true in Eq. subst y. rewrite Last.
      assert (size = n).
      { unfold layout_ok in Test,Layout. rewrite X in Test,Layout.
        rewrite !andb_true_iff,!Z.eqb_eq in Test,Layout. lia. }
      subst size. exists (new_id m base). split; [now rewrite lookup_put_name,Walk.name_eqb_refl|].
      destruct New as (_ & _ & Rest). cbn [fst snd new_id addr]. unfold installed_at. cbn [fst snd new_id addr]. split; [lia|]. split; [lia|exact Rest].
    + cbn [orb] in Prior. destruct (existsb (fun p => name_eqb y (fst p)) (declarations rest)).
      { destruct Prior as [At Zero]. split; [now rewrite lookup_put_name,Eq|].
        intros F other d Y. rewrite <- (Zero F other d Y). apply read_at_agree. intros i Range.
        apply Keep. eapply (apart s f pl rc x n obj root y size other d);
          [exact Test|exact X|exact Member| |exact Y|right; unfold at_slot; cbn in Range; lia].
        apply name_eqb_false in Eq. congruence. }
      destruct Prior as (p & At & Old). exists p. split; [now rewrite lookup_put_name,Eq|].
      pose proof Old as (_ & _ & _ & _ & _ & o & r & Obj & _ & Root & _).
      assert (Y : storage rc y = Some (o,r)) by (unfold storage; now rewrite Obj,Root).
      apply allocated_local; [exact Fresh|]. eapply unchanged_local; [exact Layout|exact Y| |].
      * intros a Inside. apply Keep. eapply apart; [exact Test|exact X|exact Member| |exact Y|exact Inside].
        apply name_eqb_false in Eq. congruence.
      * eapply widen; [| |exact Old]; cbn [fst snd]; lia.
Qed.
