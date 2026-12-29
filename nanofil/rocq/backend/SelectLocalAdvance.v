(** Once a function publishes a local in its [[frame]], the next instruction sees
    its new base address. The remaining declarations still have room
    in the reservation, and no later declaration can reuse the name. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Validate Dominance.
From Backend Require Import Plan Abi Layout Regs Amd64Machine Amd64StaticUsesLines Located Gimso SelectCopy
  SelectLocalFrame SelectLocalState SelectLocalInit SelectLocalPrefix SelectLocalZero
  SelectLocalApart SelectLocalSpace.
From Backend Require SelectRuntime.
Import ListNotations.
Local Open Scope Z_scope.

Lemma last_declaration md f earlier x n later :
  validated md -> In (IFunc f) md -> local_objects f = earlier ++ (x,n)::later ->
  existsb (fun p => name_eqb x (fst p)) later = false.
Proof.
  unfold validated,valid,valid_items. destruct (existsb _ md); [discriminate|].
  intros V I Objects. injection V as V. apply andb_true_iff in V as [_ V].
  apply forallb_forall with (x:=IFunc f) in V; [|exact I].
  change (valid_func md f = true) in V. unfold valid_func in V.
  destruct (fn_blocks f) as [|b bs]; [discriminate|].
  destruct (Cfg.block_intervals (b::bs)); [|discriminate].
  do 2 apply andb_true_iff in V as [V _]. apply andb_true_iff in V as [_ Locals].
  unfold valid_locals in Locals. do 2 apply andb_true_iff in Locals as [Locals _].
  rewrite Objects,map_app in Locals. clear Objects. induction earlier as [|p earlier IH].
  - cbn [map fst no_dups] in Locals. apply andb_true_iff in Locals as [Absent _].
    apply negb_true_iff in Absent. destruct (existsb _ later) eqn:E; [|reflexivity].
    apply existsb_exists in E as (p & At & Eq). apply name_eqb_true in Eq.
    assert (Validate.mem x (map fst later) = true) by (apply mem_in; rewrite Eq; now apply in_map).
    congruence.
  - apply IH. exact (proj2 (proj1 (andb_true_iff _ _) Locals)).
Qed.

Lemma advance w md c f pl rc st locals b ins rest j m fuel u v x n base obj root :
  let space := SelectRuntime.local_space w in let s := call_machine c in
  let next := allocated m (local_req n) base in
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  live w md c (at_inst f st locals [] b ins j m fuel) u ->
  declarations ins = (x,n)::declarations rest ->
  existsb (fun p => name_eqb x (fst p)) (declarations rest) = false ->
  layout_ok f pl rc x n = true -> storage rc x = Some (obj,root) ->
  fresh m (local_req n) base -> fst space <= base ->
  room (base+stride n,snd space) next (budget (declarations rest)) ->
  (forall a, ~ occupies s obj root a -> bytes v a = bytes u a) ->
  installed space rc s v next x n base ->
  live w md c (at_inst f st (put x (Some base) locals) [] b rest j next fuel) v.
Proof.
  intros space s next Plan Context Live Decl Last Test X Fresh Lo Room Keep New.
  unfold live in *. cbn [at_inst lc_frame lc_callers lc_mem lf_fn lf_at lf_locals remaining] in *.
  intro Objects. destruct (Live Objects) as (_ & Fn & Once & Unique & _ & All).
  split; [reflexivity|]. split; [exact Fn|]. split; [exact Once|]. split.
  { assert (Absent : forall y k, In (y,k) (local_objects f) -> lookup y locals <> Some (Some base)).
    { intros y k Member At. destruct (All pl rc Plan Context y k Member) as [_ Prior].
      destruct (existsb _ (declarations ins)); [congruence|].
      destruct Prior as (p & Eq & _ & _ & _ & Region & _). rewrite At in Eq. injection Eq as <-.
      destruct Fresh as (_ & _ & _ & Free & _). congruence. }
    intros y k z h p Y Z. rewrite !lookup_put_name. destruct (name_eqb y x) eqn:A, (name_eqb z x) eqn:B.
    - apply name_eqb_true in A,B. congruence.
    - specialize (Absent _ _ Z). congruence.
    - specialize (Absent _ _ Y). congruence.
    - exact (Unique _ _ _ _ _ Y Z). }
  split.
  - intros _. exists (base+stride n). split; [pose proof (stride_spec n); unfold space in *; lia|exact Room].
  - intros pl' rc' P C y size Member. rewrite Plan in P. injection P as <-. rewrite Context in C. injection C as <-.
    destruct (All pl rc Plan Context y size Member) as [Layout Prior]. split; [exact Layout|].
    rewrite Decl in Prior. cbn [existsb fst] in Prior.
    destruct (name_eqb y x) eqn:Eq.
    + apply name_eqb_true in Eq. subst y. rewrite Last.
      assert (size = n).
      { unfold layout_ok in Test,Layout. rewrite X in Test,Layout.
        rewrite !andb_true_iff,!Z.eqb_eq in Test,Layout. lia. }
      subst size. exists base. split; [now rewrite lookup_put_name,Walk.name_eqb_refl|exact New].
    + cbn [orb] in Prior. destruct (existsb (fun p => name_eqb y (fst p)) (declarations rest)); [now rewrite lookup_put_name,Eq|].
      destruct Prior as (p & At & Old). exists p. split; [now rewrite lookup_put_name,Eq|].
      pose proof Old as (_ & _ & _ & _ & _ & o & r & Obj & _ & Root & _).
      assert (Y : storage rc y = Some (o,r)) by (unfold storage; now rewrite Obj,Root).
      apply allocated_local; [exact Fresh|]. eapply unchanged_local; [exact Layout|exact Y| |].
      * intros a Inside. apply Keep. eapply apart; [exact Test|exact X|exact Member| |exact Y|exact Inside].
        apply name_eqb_false in Eq. congruence.
      * exact Old.
Qed.
