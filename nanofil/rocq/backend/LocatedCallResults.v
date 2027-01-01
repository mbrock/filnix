(** The caller copies both results even when it never reads them.
    The register checker includes every definition in its write set.
    The frame allocator counts the definition itself as a touch, so
    both spill ranges contain the call. *)
From Stdlib Require Import List ZArith Bool.
From Nanofil Require Import Term Maps Syntax Validate Semantics Walk.
From Backend Require Import Plan Fuse Liveness LivenessTotal FrameSlots Abi Layout Regs RegsProof
  Amd64StaticUsesLines Amd64Survives Amd64AllocatedOverlap Amd64AllocatedPoints
  Amd64AllocatedCoverage Located LocatedAllocation LocatedCuts LocatedSharedCaps LocatedSlots.
From Backend Require ResultCheck.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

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
