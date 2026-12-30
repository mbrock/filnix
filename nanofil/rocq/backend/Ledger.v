(** A function can allocate locals before it reaches a return.
    We remember their identities so that cleanup can distinguish them
    from objects that belonged to the caller on entry. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Identity.
From Backend Require Import SelectFootprint SelectRuntime SelectLocalSpace SelectBank SelectReserved.
From Backend Require History.
Import ListNotations.
Local Open Scope Z_scope.
Section Log.
Variable w : world.

(** Each recorded object was absent on entry and still has a region.
    Its region need not still be live. *)
Definition account m t := exists extra, History.carry w m t extra /\ local_rows w t extra /\
  forall b, In (Some b) (map snd extra) -> object_region b (m_regions m) = None /\
    exists r, object_region b (m_regions t) = Some r.

Lemma start m : account m m.
Proof. exists []. split; [apply History.start|]. split; intros b H; contradiction. Qed.

Lemma advance m u t : account m u -> History.paid w u t -> account m t.
Proof.
  intros (extra & Bank & Rows & New) Paid. exists extra. split; [exact (History.resume w _ _ _ _ Bank Rows Paid)|].
  destruct Paid as [P _]. split.
  - intros b Hit r At Life. destruct (New _ Hit) as [_ [s Found]]. destruct (P _ _ Found) as [Eq|Dead].
    + rewrite At in Eq. injection Eq as ->. exact (Rows _ Hit _ Found Life).
    + rewrite At in Dead. injection Dead as ->. discriminate.
  - intros b Hit. destruct (New _ Hit) as [Old [s Found]]. split; [exact Old|]. destruct (P _ _ Found); eauto.
Qed.

(** A new local consumes part of the reservation. Its fresh identity
    also rules out any earlier object with the same identity. *)
Lemma local m u base n : account m u -> fst (local_space w) <= base < snd (local_space w) ->
  0 <= n -> base+n <= snd (local_space w) -> account m (allocated u (local_req n) base).
Proof.
  intros (extra & [P Bank] & Rows & New) Bounds N End.
  exists ((TAtom EmptyString,Some (new_id u base))::extra). split.
  - split; [eapply persists_trans; [exact P|apply allocated_persists]|].
    intros c ls Prior S High Stable lo k Start K R. apply SelectBank.install. exact (Bank c ls Prior S High Stable lo k Start K R).
  - split.
    + intros b [Eq|Hit] r At Life.
      * injection Eq as <-. cbn [allocated m_regions object_region r_id] in At. rewrite oid_eqb_refl in At.
        injection At as <-. split; [exact Bounds|]. exists (base+n). split; [change (base <= base+n <= snd (local_space w)); lia|reflexivity].
      * destruct (New _ Hit) as [_ [s Found]]. rewrite (lookup_old _ _ _ _ _ Found) in At.
        change (Some s = Some r) in At. injection At as <-. exact (Rows _ Hit _ Found Life).
    + intros b [Eq|Hit].
      * injection Eq as <-. split.
        -- destruct (object_region _ (m_regions m)) as [s|] eqn:F; [|reflexivity].
           destruct (P _ _ F) as [H|H]; rewrite unused_id in H; discriminate.
        -- cbn [allocated m_regions object_region r_id]. rewrite oid_eqb_refl. eauto.
      * destruct (New _ Hit) as [Old [s Found]]. split; [exact Old|]. rewrite (lookup_old _ _ _ _ _ Found). eauto.
Qed.
End Log.
