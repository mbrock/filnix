(** A library call may change the heap while a caller still has live local objects. The return proof uses
    the saved roots to account for those changes. *)

From Stdlib Require Import List ZArith.
From Nanofil Require Import Values Memory Semantics ExternalMachine Runtime Identity.
From Backend Require Import SelectTerms SelectRuntime Located OpenIR LinkedIR.
From Backend Require SelectFreeLocated SelectFreeHeap SelectBank History FastRoom SelectLibraryLocals
  SelectInv SelectImportRoots SelectProjection ExitHistory PrivateHeap.
Local Open Scope Z_scope.
Lemma paid {extra} w (c:function_call) (L:links) ge l site xs o t :
  let m := lc_mem l in
  L ge (site_name site) = None -> regions_ok m ->
  (is_free_name (site_name site) = false -> forall b, SelectProjection.saved_row (SelectImportRoots.waiting_calls l site) b -> InitialCaps.sources_ok ge (map WPtr extra ++ xs)%list m) ->
  (if is_free_name (site_name site) then SelectFreeLocated.success ge l site xs t
   else accepted (E_link_roots extra L) ge site xs m o t) ->
  History.paid w m t /\ SelectLibraryLocals.scoped (SelectImportRoots.waiting_calls l site) m t /\
  SelectLibraryLocals.scoped (lc_callers l) m t /\
  (SelectInv.balance w true c (lc_frame l) (lc_callers l) m -> SelectInv.balance w true c (lc_frame l) (lc_callers l) t) /\
  (ExitHistory.trace w (E_link_roots extra L) (call_memory c) m -> ExitHistory.trace w (E_link_roots extra L) (call_memory c) t) /\
  (forall d e, object_region d (m_regions m) = Some (mkRegion d e Stack Live) ->
     object_region d (m_regions t) = Some (mkRegion d e Stack Live)) /\
  (2^47 <= fst (local_space w) -> stable w -> forall low n, fst (local_space w) <= low ->
    SelectLocalSpace.room (low,snd (local_space w)) m n -> SelectLocalSpace.room (low,snd (local_space w)) t n).
Proof.
  intros m Link Ok Source Reply.
  enough (H : History.paid w m t /\ SelectLibraryLocals.scoped (SelectImportRoots.waiting_calls l site) m t /\
    (SelectInv.balance w true c (lc_frame l) (lc_callers l) m -> SelectInv.balance w true c (lc_frame l) (lc_callers l) t) /\
    (ExitHistory.trace w (E_link_roots extra L) (call_memory c) m -> ExitHistory.trace w (E_link_roots extra L) (call_memory c) t) /\
    forall d e, object_region d (m_regions m) = Some (mkRegion d e Stack Live) ->
     object_region d (m_regions t) = Some (mkRegion d e Stack Live)).
  { destruct H as (Paid & Keep & Bank & Trace & Stack).
    refine (conj Paid (conj Keep (conj _ (conj Bank (conj Trace (conj Stack (FastRoom.pending c w m t Paid))))))).
    intros b n (k & lf & pd & x & z & At & Rest). apply Keep. now exists (S k),lf,pd,x,z. }
  destruct (is_free_name (site_name site)).
  - destruct Reply as (_ & _ & (p & words & _ & _ & Free) & _).
    pose proof (free_res_lifetime _ _ _ _ Free) as Life. split.
    + split.
      * apply lifetime_ids_persists; [exact Life|]. intros b obj Found.
        destruct (SelectFreeHeap.region_after _ _ _ _ _ Free Found) as [Same|(_ & _ & Same)]; eexists; exact Same.
      * intros caller locals _ Spare. exact (SelectBank.free_spare _ _ _ _ _ Spare Life).
    + split.
      * exact (SelectLibraryLocals.scope_rows _ (SelectFootprint.plain (fun _ => False)) _ _ (fun _ _ h => h)
          (fun _ _ => SelectLibraryLocals.free_rows _ _ _ _ _ Free)).
      * split; [intro Bank; exact (SelectBank.free_spare _ _ _ _ _ Bank Life)|].
        split; [intro Before; eapply ExitHistory.freed; eassumption|].
        intros d e F. destruct (SelectFreeHeap.region_after _ _ _ _ _ Free F) as [Same|[Bad _]]; [exact Same|discriminate].
  - pose proof Reply as [[depth Step] Boundary].
    assert (Rooted : E_roots extra ge site xs m o t).
    { destruct depth; [exact (proj2 Step)|]. cbn [E_n_roots] in Step. unfold LinkedIR.extend_roots in Step. now rewrite Link in Step. }
    pose proof (PrivateHeap.effect_arguments _ _ _ _ _ _ _ Rooted) as Safe.
    assert (Bank : forall caller ls, SelectBank.spare w caller ls m -> SelectBank.spare w caller ls t).
    { intros caller ls Spare High Stable lo n Start N Room.
      exact (SelectBank.library_reserved _ _ _ _ _ _ _ _ _ _ Safe (Z.le_trans _ _ _ High Start) (Spare High Stable lo n Start N Room)). }
    assert (Paid : History.paid w m t) by (split; [exact (proj2 (library_rows _ _ _ _ _ _ Safe))|intros caller ls _; apply Bank]).
    split; [exact Paid|]. split.
    + exact (SelectLibraryLocals.scope_rows _ (SelectFootprint.plain (fun _ => False)) _ _ (fun _ _ h => h)
          (fun b S => SelectLibraryLocals.outside_rows _ _ _ _ _ _ _ (Source eq_refl b S) Ok Safe)).
    + split; [apply Bank|]. split; [intro Before; eapply ExitHistory.returned; eassumption|].
      intros d e F. apply (proj1 (lifetimes site m _ t (Boundary Ok)) d _ F). left. discriminate.
Qed.
