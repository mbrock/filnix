(** The emitter writes every [[phi]] result, even if the block never
    reads it. The register check includes every destination at the
    block header, and the frame allocator touches them all at the
    same point. Neither argument requires the results to be live. *)
From Stdlib Require Import List Bool ZArith.
From Nanofil Require Import Term Maps Syntax Validate Semantics Walk Single.
From Backend Require Import Plan Fuse Liveness LivenessTotal FrameSlots Abi Layout Regs RegsProof
  Amd64StaticUsesLines Amd64Survives Amd64AllocatedOverlap Amd64AllocatedPoints
  Amd64AllocatedCoverage Located LocatedAllocation LocatedCuts LocatedEdges
  LocatedSharedCaps LocatedSlots SelectLayout SelectMoveBindings.
From Backend Require Import SelectMoveSchedule.
From Backend Require LocatedLive SelectPhiAgreement SelectPhiTable.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Header.
Context (md : Syntax.module) (f : func) (pl : plan) (rc : rctx) (b : block)
  (V : valid md = Some true) (M : In (IFunc f) md)
  (L : lower_function (module_symbols md) f = Some pl)
  (C : allocated_context (module_symbols md) f pl = Some rc) (B : In b (fn_blocks f)).
Let pm := allocated_placement f pl rc.
Let dest n := In n (map phi_name (b_phis b)).

Lemma registers n d r : dest n -> dest d -> pm_home pm n = HReg r -> pm_home pm d = HReg r -> n = d.
Proof.
  intros N D X Y. destruct (register_number _ _ _ _ C) as (tm & rm & A & Index & Get).
  destruct (Get _ _ X) as (t & T & R). destruct (Get _ _ Y) as (u & U & S).
  destruct (checked_assignment _ _ _ _ _ _ A R) as (ins & outs & extra & _ & Pass).
  pose proof (lower_aligned _ _ _ L) as Aligned.
  destruct (In_nth_error _ _ B) as (i & At).
  destruct (block_groups _ _ _ _ Aligned At) as (eb & gs & E & _ & Phis & _).
  assert (Labels : map eb_label (allocated_blocks pl) = map b_label (fn_blocks f)).
  { clear -Aligned. unfold aligned_function in Aligned.
    induction Aligned as [|a e xs ys [ps [Eq _]] _ IH]; [reflexivity|]. cbn [map]. now rewrite Eq,IH. }
  destruct (LocatedLive.facts _ _ V M) as (_ & _ & _ & _ & Unique & _). rewrite <- Labels in Unique.
  destruct (index_block _ tm _ Unique (nth_error_In _ _ E)) as [rb [InBlock _ _ Header _ _]].
  rewrite <- Phis in Header. destruct (check_rblocks_in _ _ _ _ _ _ _ Pass InBlock) as (start & _ & _ & Check).
  destruct (Nat.eq_dec t u) as [Eq|Ne]; [subst u; exact (Index _ _ _ T U)|].
  exfalso. eapply no_dup_hregs_inj; [exact Check| | |exact Ne|exact R|exact S].
  - apply Amd64Survives.union_keeps_uses. exact (proj2 (phi_member _ _ rm rb b _ _ Index Header T ltac:(congruence)) N).
  - apply Amd64Survives.union_keeps_uses. exact (proj2 (phi_member _ _ rm rb b _ _ Index Header U ltac:(congruence)) D).
Qed.

Lemma simultaneous n d : dest n -> dest d -> exists x, overlap f x (fun a => a = n \/ a = d).
Proof.
  intros N D. destruct (fused_blocks (fn_params f) (fn_blocks f)) as [bs|] eqn:F;
    [|unfold lower_function in L; rewrite F in L; discriminate].
  destruct (LocatedSlots.fused_member _ _ _ F B) as (fis & _ & Block).
  apply in_split in Block as (pre & post & Split).
  exists (1 + block_points pre + 0). intros fs rs G _ Ranges. rewrite F in G. injection G as <-.
  split; [exact (ranges_ordered _ _ _ Ranges)|]. intros r I Either.
  destruct (temp_liveness bs) as [[lin lout]|] eqn:Live; [|unfold temp_ranges in Ranges; rewrite Live in Ranges; discriminate].
  eapply ranges_cover_point; [exact Live|exact Ranges|exact I|]. apply spans_here.
  rewrite Split. apply block_touch. left. split; [reflexivity|]. destruct Either as [->| ->]; assumption.
Qed.

(** A flight can share its lower with a parameter. A phi definition
    is neither a flight nor a parameter, so that exception cannot
    identify two phi roots. *)
Lemma no_flight n q : dest n -> copies f n q -> False.
Proof.
  intros N [_ (op & args & Only)]. apply in_map_iff in N as ([d k pairs] & Eq & Ph).
  cbn [phi_name] in Eq. subst n.
  assert (In (d,DPhi (Phi d k pairs)) (all_defs f)) as Def.
  { unfold all_defs. apply in_or_app. right. apply in_flat_map. exists b. split; [exact B|].
    apply in_or_app. left. apply in_map_iff. now exists (Phi d k pairs). }
  discriminate (only_def _ _ _ _ Only Def).
Qed.

Lemma roots n d off : dest n -> dest d -> pm_lower pm n = HSlot off -> pm_lower pm d = HSlot off -> n = d.
Proof.
  intros N D X Y. destruct (decide_name n d) as [Eq|Ne]; [exact Eq|].
  destruct (classify_slots _ _ _ _ _ _ _ V M L C Ne X Y) as [Pool|[Copy|[Copy|[q [Copy _]]]]].
  - destruct (simultaneous _ _ N D) as [x Both]. exact (pooled_apart _ _ _ _ _ _ L Both Pool).
  - contradiction (no_flight _ _ N Copy).
  - contradiction (no_flight _ _ D Copy).
  - contradiction (no_flight _ _ N Copy).
Qed.

Lemma payloads n d h : dest n -> dest d -> pm_home pm n = h -> pm_home pm d = h -> n = d.
Proof.
  intros N D X Y. destruct h as [r|off|a flag].
  - exact (registers _ _ _ N D X Y).
  - destruct (simultaneous _ _ N D) as [x Both].
    exact (overlapping_payloads _ _ _ _ _ _ _ _ V M L (slot_context _ _ _ _ C) Both (eq_sym X) (eq_sym Y)).
  - pose proof (ghost_owner (module_symbols md) f) as Owner. unfold function_placement in Owner.
    rewrite L,C in Owner. transitivity a; [symmetry|]; apply (Owner _ W a flag); left; symmetry; assumption.
Qed.

(** The lower of a pointer occupies a root slot. No payload can
    occupy that slot, even the address of the same pointer. *)
Lemma apart n d pairs : In (Phi d P pairs) (b_phis b) -> pm_home pm n <> pm_lower pm d.
Proof.
  intros Ph Eq.
  assert (Def : In (d,P) (function_temps f)).
  { unfold function_temps. apply in_or_app. right. apply in_flat_map. exists b. split; [exact B|].
    apply in_or_app. left. apply in_map_iff. now exists (Phi d P pairs). }
  destruct (pm_lower pm d) as [r|off|a flag] eqn:Low.
  - cbn [pm allocated_placement pm_lower] in Low. unfold lower_home in Low.
    destruct (has_home _ _ _); [destruct (slot _ _)|]; discriminate.
  - exact (root_excludes_payload _ _ _ _ _ _ _ V M L (slot_context _ _ _ _ C) Def (eq_sym Low) (eq_sym Eq)).
  - cbn [pm allocated_placement pm_lower] in Low. unfold lower_home in Low.
    assert (flag = true) by (destruct (has_home _ _ _) in Low; [destruct (slot _ _) in Low|]; congruence).
    subst flag. cbn [pm allocated_placement pm_home] in Eq. unfold temp_home in Eq.
    destruct (has_home _ _ _); [destruct (key_pm_loc _ _) as [[]|]|]; discriminate.
Qed.

Lemma owner n k pairs d j args h :
  In (Phi n k pairs) (b_phis b) -> In (Phi d j args) (b_phis b) ->
  occupies pm n k h -> occupies pm d j h -> n = d.
Proof.
  intros N D X Y.
  assert (A : dest n) by (apply in_map_iff; now exists (Phi n k pairs)).
  assert (Z : dest d) by (apply in_map_iff; now exists (Phi d j args)).
  destruct X as [X|[-> X]],Y as [Y|[-> Y]].
  - exact (payloads _ _ _ A Z (eq_sym X) (eq_sym Y)).
  - exfalso. apply (apart n d args D). congruence.
  - exfalso. apply (apart d n pairs N). congruence.
  - destruct h as [r|off|a flag].
    + cbn [pm allocated_placement pm_lower] in X. unfold lower_home in X.
      destruct (has_home _ _ _) in X; [destruct (slot _ _) in X|]; discriminate.
    + exact (roots _ _ _ A Z (eq_sym X) (eq_sym Y)).
    + pose proof (ghost_owner (module_symbols md) f) as Owner. unfold function_placement in Owner.
      rewrite L,C in Owner. transitivity a; [symmetry|]; apply (Owner _ P a flag); right; auto.
Qed.

Lemma names : NoDup (map phi_name (b_phis b)).
Proof.
  pose proof (valid_function_temps _ _ V M) as U. unfold function_temps in U.
  apply in_split in B as (pre & post & Eq). rewrite Eq,flat_map_app,map_app in U.
  apply NoDup_app_remove_l in U. rewrite map_app in U. apply NoDup_app_remove_l in U.
  cbn [flat_map] in U. rewrite map_app in U. apply NoDup_app_remove_r in U.
  rewrite map_app in U. apply NoDup_app_remove_r in U. rewrite map_map in U.
  erewrite map_ext; [exact U|]. now intros [d k pairs].
Qed.

(** We count the destinations before the checker removes any repeated
    request. The result also covers assignments that emit no move. *)
Theorem destinations p : NoDup (map fst (flat_map (requests pm p) (b_phis b))).
Proof.
  assert (Own : forall n k pairs h, In h (map fst (requests pm p (Phi n k pairs))) -> occupies pm n k h).
  { intros n k pairs h. unfold requests,occupies. destruct (lookup _ _) as [[]|]; try contradiction;
      destruct k; cbn [map fst In]; intuition congruence. }
  enough (All : forall ps, incl ps (b_phis b) -> NoDup (map phi_name ps) ->
    NoDup (map fst (flat_map (requests pm p) ps))) by (apply All; [apply incl_refl|exact names]).
  induction ps as [|[n k pairs] ps IH]; [constructor|].
  intros Sub U. inversion U as [|? ? Fresh Rest]; subst.
  cbn [flat_map]. rewrite map_app. apply NoDup_app.
  - assert (Head : In (Phi n k pairs) (b_phis b)) by (apply Sub; now left).
    unfold requests. destruct (lookup _ _) as [[]|]; destruct k; cbn [map fst];
      repeat constructor; cbn [In]; try tauto; pose proof (apart n n pairs Head); intuition congruence.
  - apply IH; [intros a H; apply Sub; now right|exact Rest].
  - intros h H I. apply in_map_iff in I as (op & Eq & I). apply in_flat_map in I as ([d j args] & Member & InOp).
    assert (n = d).
    { eapply (owner n k pairs d j args h); [apply Sub; now left|apply Sub; now right|exact (Own n k pairs h H)|].
      apply Own with (pairs:=args). apply in_map_iff. now exists op. }
    subst d. apply Fresh. apply in_map_iff. now exists (Phi n j args).
Qed.
End Header.

(** Once the source widths agree, the two schedulers emit the same
    lines. Validation supplies both the table entry and the distinct
    destinations, even for a block with unused results. *)
Theorem lines md f pl rc b l p tag :
  valid md = Some true -> In (IFunc f) md ->
  lower_function (module_symbols md) f = Some pl ->
  allocated_context (module_symbols md) f pl = Some rc ->
  find_block l (fn_blocks f) = Some b ->
  let pm := allocated_placement f pl rc in
  (forall n k, typed pm n k = true -> temp_is_w rc n = class_eqb k W) ->
  forallb (supports pm p) (b_phis b) = true -> forallb real (operations pm p (b_phis b)) = true ->
  redge_moves rc p (To l) tag = compile_pmoves (map move (operations pm p (b_phis b))).
Proof.
  intros V M L C Found pm Width Supported Physical.
  apply (SelectPhiAgreement.lines f pl rc p Width l tag _
    (SelectPhiTable.target _ _ _ _ _ _ _ V M L C Found) Supported Physical).
  apply NoDup_filter. apply (NoDup_map_inv fst).
  apply (destinations _ _ _ _ _ V M L C (proj1 (find_block_in _ _ _ Found))).
Qed.
