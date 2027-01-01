(** The entry checker searches all definitions for the first argument
    that claims a [[home]]. The allocator separates simultaneous inputs,
    so the search finds exactly the argument that owns the word. *)
From Stdlib Require Import List Bool ZArith.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Plan Abi Layout Regs Amd64Survives Amd64StaticUsesLines
  Located LocatedAllocation SelectRep SelectHomes SelectParameterHomes SelectParamWords.
From Backend Require LocatedCuts SelectForwardTrace.
Import ListNotations.

Definition dest rc a := match key_pm_loc rc a with
  | Some (PmReg h) => HReg h | Some (PmSlot d) => HSlot d | _ => HSlot 0 end.
Definition position n (lo : bool) := if lo then KLower (KTmp n) else KTmp n.

Section Function.
Context (md : Syntax.module) (f : func) (pl : plan) (rc : rctx).
Hypothesis V : valid md = Some true.
Hypothesis M : In (IFunc f) md.
Hypothesis Lw : lower_function (module_symbols md) f = Some pl.
Hypothesis C : allocated_context (module_symbols md) f pl = Some rc.
Let pm := allocated_placement f pl rc.

Lemma real a : belongs f a -> match dest rc a with
  | HReg r => place rc a (inl r) | HSlot d => slot (rc_cx rc) a = Some d | _ => False end.
Proof.
  intro A. destruct (exists_place _ _ _ _ V M Lw C _ A) as [[r|d] H].
  - destruct H as (n & -> & R). unfold dest. cbn [key_pm_loc]. rewrite R. now exists n.
  - cbn [place] in H. unfold dest,key_pm_loc. destruct A as [n N|n N|]; rewrite H; try reflexivity.
    destruct (nm_find _ _) eqn:R; [now exists n|reflexivity].
Qed.

Lemma distinct a b : belongs f a -> belongs f b -> dest rc a = dest rc b -> a = b.
Proof.
  intros A B E. pose proof (real _ A) as X. pose proof (real _ B) as Y. rewrite E in X.
  destruct (dest rc b) as [r|d|]; [exact (unique _ _ _ _ V M Lw C _ _ (inl r) A B X Y)|
    exact (separated _ _ _ _ V M Lw C _ _ _ A B X Y)|contradiction].
Qed.

Lemma allocated n k : In (k,n) (fn_params (private_body f)) -> pm_home pm n = dest rc (KTmp n) /\
  (k = P -> pm_lower pm n = dest rc (KLower (KTmp n))).
Proof.
  intro I. assert (N : input f n) by (apply in_map_iff; exists (k,n); auto).
  assert (Keep : has_home (function_temps f) (materialized f (allocated_blocks pl)) n = true).
  { unfold has_home. apply andb_true_iff. split.
    - apply existsb_exists. exists n. split; [apply in_or_app; left; exact N|apply term_eqb_refl].
    - destruct (lookup _ _) as [j|] eqn:E; [|reflexivity].
      apply lookup_some_in in E as (m & Eq & J). apply term_eqb_eq in Eq. subst m.
      pose proof (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ V M) J (named _ _ _ I)) as Eq.
      subst j. destruct (kind _ _ _ _ _ Lw I) as [->|[->|[->|[->| ->]]]]; reflexivity. }
  unfold pm. cbn [allocated_placement pm_home pm_lower]. unfold temp_home,lower_home. rewrite Keep. split.
  - pose proof (real _ (payload f n N)) as H. unfold dest in *. cbn [key_pm_loc] in H |- *.
    destruct (nm_find _ _) eqn:R; [reflexivity|]. destruct (slot _ _) eqn:S; [reflexivity|].
    cbn [option_map] in H. congruence.
  - intros ->. pose proof (real _ (root f n I)) as H. unfold dest in *. cbn [key_pm_loc] in H |- *.
    destruct (slot _ _) eqn:S; [reflexivity|]. cbn [option_map] in H. congruence.
Qed.

Lemma assigned_word n k arg lo : In (k,n) (fn_params (private_body f)) -> lookup n (args_of (private_body f)) = Some arg ->
  (lo = true -> k = P) -> assigned pm (args_of (private_body f)) (dest rc (position n lo)) n lo = true.
Proof.
  intros I A Low. destruct (allocated _ _ I) as [Home Lower].
  assert (Input : forall j m, In (j,m) (fn_params (private_body f)) -> belongs f (KTmp m)) by
    (intros j m J; constructor; apply in_map_iff; exists (j,m); auto).
  assert (B : belongs f (position n lo)) by (destruct lo; [pose proof (Low eq_refl) as E; subst k; now constructor|exact (Input _ _ I)]).
  set (h := dest rc (position n lo)).
  assert (Main : same_home h (pm_home pm n) = negb lo).
  { rewrite Home. destruct lo; [|apply SelectForwardTrace.same_home_refl].
    destruct (same_home _ _) eqn:E; [|reflexivity]. apply same_home_eq in E.
    pose proof (distinct _ _ B (Input _ _ I) E). discriminate. }
  assert (Claim : claims pm (args_of (private_body f)) h (n,k) = true).
  { unfold claims. rewrite A,Main. destruct lo; [|reflexivity].
    rewrite (Low eq_refl),(Lower (Low eq_refl)). apply SelectForwardTrace.same_home_refl. }
  unfold assigned,owner. destruct (find _ _) as [[m j]|] eqn:F.
  - apply find_some in F as [At Test]. unfold claims in Test. destruct (lookup m (args_of (private_body f))) as [a|] eqn:D; [|discriminate].
    destruct (binding _ _ V M _ _ D) as (t & J & _).
    pose proof (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ V M) At (named _ _ _ J)) as E. subst j.
    destruct (allocated _ _ J) as [U W]. rewrite U in Test.
    assert (Eq : n = m).
    { apply orb_true_iff in Test as [X|X].
      - apply same_home_eq in X. pose proof (distinct _ _ B (Input _ _ J) X) as Eq.
        destruct lo; inversion Eq; reflexivity.
      - destruct t; try discriminate. rewrite (W eq_refl) in X. apply same_home_eq in X.
        pose proof (distinct _ _ B (root _ _ J) X) as Eq. destruct lo; inversion Eq; reflexivity. }
    subst m. rewrite Main,term_eqb_refl. now destruct lo.
  - apply find_none with (x:=(n,k)) in F; [congruence|exact (named _ _ _ I)].
Qed.
End Function.
