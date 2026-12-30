(** How much space does the function still have when it reaches its
    first instruction? The caller reserved room for every local, and
    the compiler has skipped only line numbers in the first [[block]]. *)
From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Memory Semantics Dominance.
From Backend Require Import Fuse Abi Located Gimso SelectCopy SelectLocalSpace SelectLocalPrefix SelectLocalState SelectLocalInit.
From Backend Require SelectRuntime.
Import ListNotations.
Local Open Scope Z_scope.

Definition pending f := map (fun xn => (fst xn, @None Values.oid)) (local_objects f).

Lemma undeclared f x n : In (x,n) (local_objects f) -> lookup x (pending f) = Some None.
Proof.
  unfold pending. induction (local_objects f) as [|[y size] rest IH]; [contradiction|].
  simpl. destruct (name_eqb x y) eqn:E; [reflexivity|].
  intros [Same|Member]; [injection Same as ->; now apply name_eqb_false in E|now apply IH].
Qed.

Lemma no_declarations xs : prepared_insts xs = [] -> declarations xs = [].
Proof.
  induction xs as [|i xs IH]; [reflexivity|]. destruct i; try discriminate. apply IH.
Qed.

Lemma start_live w md c f st cs m fuel b bs locs rest u s :
  SelectRep.active md s (at_inst f st (pending f) cs (b_label b) rest (b_jump b) m fuel) u -> fn_blocks f = b :: bs ->
  b_insts b = locs ++ rest -> prepared_insts locs = [] ->
  (local_objects f <> [] -> (cs <> [] -> nested_kind md f) /\ (f = call_function c \/ SelectRuntime.nested md) /\
    room (local_cursor (fst (SelectRuntime.local_space w)) cs,snd (SelectRuntime.local_space w)) m (cost f) /\ once f = true /\
    forall pl rc, lower_function (module_symbols md) f = Some pl ->
      Amd64StaticUsesLines.allocated_context (module_symbols md) f pl = Some rc -> locals_ok f pl rc = true /\
      forall x n, In (x,n) (local_objects f) -> uninstalled rc s u x) ->
  live w md c (at_inst f st (pending f) cs (b_label b) rest (b_jump b) m fuel) u.
Proof.
  intros Active Blocks Insts Empty At. unfold live. rewrite (active_base _ _ _ _ Active).
  cbn [used_to at_inst lc_frame lf_fn lc_mem lc_callers lf_at lf_locals remaining].
  intro Nonempty. destruct (At Nonempty) as [Kind [Fn [Room [Once Layout]]]].
  destruct (entry_only _ _ _ Once Blocks) as [Decl _]. rewrite Insts in Decl.
  pose proof (no_declarations _ Empty) as Skip. unfold declarations in Decl,Skip.
  rewrite flat_map_app,Skip in Decl. simpl in Decl.
  change (local_objects f = declarations rest) in Decl. rewrite <- Decl.
  split; [exact Kind|]. split; [exact Fn|]. split; [exact Once|]. split.
  { split; [intros x n y k base Member _ Eq|intros x n base Member Eq];
      rewrite (undeclared _ _ _ Member) in Eq; discriminate. }
  assert (Offset : forall a : Z, (match local_objects f with [] => a | ls => a + budget ls - budget (local_objects f) end) = a).
  { intro a. destruct (local_objects f); lia. }
  rewrite Offset. split; [apply cursor_low|]. split.
  { unfold cost. pose proof (budget_nonnegative (local_objects f)). lia. }
  split; [exact (proj1 (proj2 (proj2 Room)))|]. split.
  - intros _. exact Room.
  - intros pl rc Plan Ctx x n Member. assert (Seen : existsb (fun p => name_eqb x (fst p)) (local_objects f) = true).
    { apply existsb_exists. exists (x,n). split; [exact Member|apply Walk.name_eqb_refl]. }
    destruct (Layout pl rc Plan Ctx) as [Check Zero].
    rewrite Seen. split; [|exact (conj (undeclared f x n Member) (Zero x n Member))].
    apply andb_true_iff in Check as [_ Test].
    apply forallb_forall with (x:=(x,n)) in Test; assumption.
Qed.
