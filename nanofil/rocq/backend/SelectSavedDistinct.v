(** The caller copies both results even when it never reads them.
    The register checker includes every definition in its write set.
    The frame allocator counts the definition itself as a touch, so
    both spill ranges contain the call. *)
From Stdlib Require Import List ZArith Bool.
From Nanofil Require Import Term Maps Syntax Validate Semantics Walk.
From Backend Require Import Plan Fuse Liveness LivenessTotal FrameSlots Abi Layout Regs RegsProof
  Amd64StaticUsesLines Amd64Survives Amd64AllocatedOverlap Amd64AllocatedPoints
  Amd64AllocatedCoverage Located LocatedAllocation LocatedCuts LocatedSharedCaps LocatedSlots.
From Backend Require ResultCheck LocatedBindings SelectSavedLayout SelectSavedSuspend.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Module S := SelectSavedSuspend.
Module L := SelectSavedLayout.

Lemma registers sy f pl rc eb ei x y r :
  allocated_context sy f pl = Some rc -> In eb (allocated_blocks pl) -> In ei (eb_insts eb) ->
  In x (einst_defs ei) -> In y (einst_defs ei) ->
  pm_home (allocated_placement f pl rc) x = HReg r ->
  pm_home (allocated_placement f pl rc) y = HReg r -> x = y.
Proof.
  intros C Block Inst X Y Rx Ry. destruct (register_number _ _ _ _ C) as (tm & rm & A & Index & Get).
  destruct (Get _ _ Rx) as (t & T & R). destruct (Get _ _ Ry) as (u & U & Q).
  destruct (checked_assignment _ _ _ _ _ _ A R) as (ins & outs & extra & _ & Pass).
  set (bm := number_eblocks_labels (allocated_blocks pl) O nm_empty).
  destruct (Amd64Survives.numbered_block tm bm eb _ Block) as (rb & B & Is).
  pose proof (Amd64Survives.numbered_instruction tm _ _ Inst) as I.
  rewrite <- Is in I. apply in_split in I as (pre & tail & At).
  destruct (check_rblocks_in _ _ _ _ _ _ _ Pass B) as (live & _ & Check & _).
  unfold rev' in Check. rewrite <- rev_alt, At, rev_app_distr in Check.
  cbn [rev] in Check. rewrite <- app_assoc in Check.
  destruct (check_rinsts_rev_app_some _ _ _ _ _ _ Check) as (mid & _ & Head).
  cbn [app check_rinsts_rev] in Head.
  destruct (negb (no_dup_hregs _ _)) eqn:Unique in Head; [discriminate|].
  apply negb_false_iff in Unique. destruct (Nat.eq_dec t u) as [->|Ne]; [exact (Index _ _ _ T U)|].
  exfalso. eapply no_dup_hregs_inj; [exact Unique| | |exact Ne|exact R|exact Q].
  all: apply Amd64Survives.union_keeps_uses, (proj2 (nset_of_list_spec _)), filter_keep_dom_iff;
    split; [|congruence].
  - exact (Amd64Survives.numbered_use _ _ _ _ T X).
  - exact (Amd64Survives.numbered_use _ _ _ _ U Y).
Qed.

Section Call.
Context (md : Syntax.module) (f : func) (pl : plan) (rc : rctx) (b : block)
  (res : call_result) (g : name) (args : list arg)
  (V : valid md = Some true) (M : In (IFunc f) md)
  (Low : lower_function (module_symbols md) f = Some pl)
  (C : allocated_context (module_symbols md) f pl = Some rc) (B : In b (fn_blocks f))
  (I : In (Call res (Global g) args) (b_insts b)).
Let pm := allocated_placement f pl rc.
Let defs := inst_temp_defs (Call res (Global g) args).

Lemma simultaneous x y : In x (map fst defs) -> In y (map fst defs) ->
  exists p, overlap f p (fun a => a = x \/ a = y).
Proof.
  intros X Y. destruct (ResultCheck.plan_blocks _ _ _ Low) as (bs & payload & ret & F & _).
  destruct (LocatedSlots.fused_member _ _ _ F B) as (fis & Fuse & Block).
  unfold LocatedStages.fuses in Fuse.
  apply (ResultCheck.fused_call _ res g args _ _ _ _ _ (Nat.le_refl _)) in Fuse.
  pose proof (proj2 Fuse (or_introl (proj2 (ResultCheck.prepared_call res g args _) I))) as Here.
  apply in_split in Here as (xs & ys & A). apply in_split in Block as (pre & post & Split).
  exists (1 + block_points pre + (1 + Zlength xs)). intros fs rs G _ Ranges. rewrite F in G. injection G as <-.
  split; [exact (ranges_ordered _ _ _ Ranges)|]. intros r Member Either.
  destruct (temp_liveness bs) as [[lin lout]|] eqn:Live; [|unfold temp_ranges in Ranges; rewrite Live in Ranges; discriminate].
  eapply ranges_cover_point; [exact Live|exact Ranges|exact Member|]. apply spans_here.
  rewrite Split. apply block_touch. right. right. exists xs, (FPlain (Call res (Global g) args)), ys.
  split; [exact A|]. split; [reflexivity|]. left. destruct Either as [->| ->]; assumption.
Qed.

(** A flight may share a parameter's root. The defining instruction
    of a call result rules out that exception. *)
Lemma no_flight x q : In x (map fst defs) -> copies f x q -> False.
Proof.
  intros X [_ (op & vs & Only)]. apply in_map_iff in X as (pair & <- & P).
  assert (In (fst pair,DInst (Call res (Global g) args)) (all_defs f)) as Def.
  { apply in_or_app. right. apply in_flat_map. exists b. split; [exact B|].
    apply in_or_app. right. apply in_flat_map. eexists. split; [exact I|].
    apply in_map_iff. now exists pair. }
  discriminate (only_def _ _ _ _ Only Def).
Qed.

Lemma roots x y : In x (map fst defs) -> In y (map fst defs) -> pm_lower pm x = pm_lower pm y -> x = y.
Proof.
  intros X Y Eq. destruct (decide_name x y) as [E|Ne]; [exact E|].
  destruct (pm_lower pm y) as [r|off|a flag] eqn:H.
  - cbn [pm allocated_placement pm_lower] in H. unfold lower_home in H.
    destruct (has_home _ _ _) in H; [destruct (slot _ _) in H|]; discriminate.
  - destruct (classify_slots _ _ _ _ _ _ _ V M Low C Ne Eq H) as [Pool|[Copy|[Copy|[q [Copy _]]]]].
    + destruct (simultaneous _ _ X Y) as [p Both]. exact (pooled_apart _ _ _ _ _ _ Low Both Pool).
    + contradiction (no_flight _ _ X Copy).
    + contradiction (no_flight _ _ Y Copy).
    + contradiction (no_flight _ _ X Copy).
  - pose proof (ghost_owner (module_symbols md) f) as Owner. unfold function_placement in Owner.
    rewrite Low,C in Owner. transitivity a; [symmetry|]; apply (Owner _ P a flag); right; auto.
Qed.

Lemma apart x y : In (y,P) defs -> pm_home pm x <> pm_lower pm y.
Proof.
  intros Y Eq. assert (Def : In (y,P) (function_temps f)).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [exact B|]. apply in_or_app. right.
    apply in_flat_map. eexists. split; [exact I|exact Y]. }
  destruct (pm_lower pm y) as [r|off|a flag] eqn:H.
  - cbn [pm allocated_placement pm_lower] in H. unfold lower_home in H.
    destruct (has_home _ _ _) in H; [destruct (slot _ _) in H|]; discriminate.
  - exact (root_excludes_payload _ _ _ _ _ _ _ V M Low (slot_context _ _ _ _ C) Def (eq_sym H) (eq_sym Eq)).
  - cbn [pm allocated_placement pm_lower] in H. unfold lower_home in H.
    assert (flag = true) by (destruct (has_home _ _ _) in H; [destruct (slot _ _) in H|]; congruence).
    subst flag. cbn [pm allocated_placement pm_home] in Eq. unfold temp_home in Eq.
    destruct (has_home _ _ _); [destruct (key_pm_loc _ _) as [[]|]|]; discriminate.
Qed.
End Call.

(** Validation gives the two results different names. Lowering puts
    both names on the same instruction, so the argument also covers
    a caller that immediately returns without using either result. *)
Theorem distinct md f pl rc g b res args eb idx payload reads tag n ch :
  let sy := module_symbols md in
  valid md = Some true -> In (IFunc f) md -> lower_function sy f = Some pl ->
  allocated_context sy f pl = Some rc -> In (IFunc g) md -> In b (fn_blocks f) ->
  In (Call res (Global (fn_name g)) args) (b_insts b) ->
  In eb (allocated_blocks pl) -> In (EPlain idx (PAbi (S.actions g tag n args ch))) (eb_insts eb) ->
  lower_inst sy payload reads (FPlain (Call res (Global (fn_name g)) args)) =
    Some (PAbi (S.actions g tag n args ch)) ->
  NoDup (L.homes_for (function_placement sy f) res).
Proof.
  intros sy V M Low C G B I EB Emitted Lower.
  pose proof (proj1 (forallb_forall _ _) (proj1 (proj2 (LocatedBindings.block_checks _ _ _ V M B))) _ I) as Ok.
  destruct (L.shape _ _ _ _ _ _ _ _ _ _ V G Ok Lower) as (x & y & i & j & -> & Row & Fast).
  assert (Ne : x <> y).
  { pose proof (valid_function_temps _ _ V M) as U. unfold function_temps in U.
    apply in_split in B as (pre & post & Eq). rewrite Eq,flat_map_app,map_app in U.
    apply NoDup_app_remove_l in U. rewrite map_app in U. apply NoDup_app_remove_l in U.
    cbn [flat_map] in U. rewrite map_app in U. apply NoDup_app_remove_r in U.
    rewrite map_app in U. apply NoDup_app_remove_l in U.
    apply in_split in I as (xs & ys & A). rewrite A,flat_map_app,map_app in U. apply NoDup_app_remove_l in U.
    cbn [flat_map] in U. rewrite map_app in U. apply NoDup_app_remove_r in U.
    change (NoDup [x;y]) in U. inversion U as [|? ? Fresh _]. intros ->. apply Fresh. now left. }
  set (pm := allocated_placement f pl rc).
  assert (Addr : pm_home pm x <> pm_home pm y).
  { intro Eq. apply Ne. destruct (pm_home pm y) as [r|off|a flag] eqn:H.
    - refine (registers _ _ _ _ _ _ _ _ _ C EB Emitted _ _ Eq H).
      all: destruct Row as [E|[E|[E|[]]]]; injection E as <- <- <-; injection Fast as <-; simpl; auto.
    - destruct (simultaneous _ _ _ _ _ _ _ Low B I x y (or_introl eq_refl) (or_intror (or_introl eq_refl))) as [p Both].
      exact (overlapping_payloads _ _ _ _ _ _ _ _ V M Low (slot_context _ _ _ _ C) Both (eq_sym Eq) (eq_sym H)).
    - pose proof (ghost_owner sy f) as Owner. unfold function_placement in Owner.
      rewrite Low,C in Owner. transitivity a; [symmetry|]; apply (Owner _ W a flag); left; symmetry; assumption. }
  assert (Root : pm_lower pm x <> pm_lower pm y).
  { intro Eq. apply Ne. exact (roots _ _ _ _ _ _ _ _ V M Low C B I x y
      (or_introl eq_refl) (or_intror (or_introl eq_refl)) Eq). }
  pose proof (apart _ _ _ _ _ _ _ _ V M Low C B I) as Sep.
  unfold function_placement. rewrite Low,C. fold pm.
  destruct Row as [E|[E|[E|[]]]]; injection E as <- <- <-.
  all: cbn [L.homes_for LocatedBindings.destinations flat_map fst snd app];
    repeat constructor; cbn [In]; intuition (try congruence).
  all: match goal with
  | H : pm_home _ ?a = pm_lower _ ?d |- _ => exact (Sep a d ltac:(simpl; auto) H)
  | H : pm_lower _ ?d = pm_home _ ?a |- _ => exact (Sep a d ltac:(simpl; auto) (eq_sym H))
  end.
Qed.
