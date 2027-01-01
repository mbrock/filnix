(** A checked load or store can absorb the [[flight]] that computes
    its address. The emitter then leaves the address in RAX, even
    when the allocator spilled both operands. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Asm Plan Fuse Abi Layout Emit EmitInst Regs Amd64Survives
  Amd64StaticUsesLines Amd64EmitAllocation Amd64Lowering Amd64Compiled Located LocatedAllocation
  SelectDriver SelectFamilies SelectSpill SelectOffset SelectLoadForm SelectOperands.
From Backend Require SelectOffsetForms SelectPairForms SelectFusedChecks SelectAddressItems SelectJumpInput
  SelectCopyItems SelectPollLayout SelectInstall SelectRep SelectLet Amd64Frame Amd64EmitFrame
  Amd64EmitKinds LocatedSharedCaps LocatedBindings.
Import ListNotations.
Local Open Scope Z_scope.

(** A copy needs no arithmetic. Addition and subtraction use the
    same operand forms as a flight that survives selection. *)
Lemma offset rc a t y p q : SelectPairForms.bounded rc ->
  locate rc (Tmp a) = Some p -> locate rc y = Some q ->
  offset_ok rc t (FAddress (Tmp a)) (FValue y) None p q = true.
Proof.
  intros Bounds A B. destruct t; [| |reflexivity]; apply SelectOffsetForms.checked;
    first [assumption | now left | now right | exact A | exact B | reflexivity].
Qed.

(** ## Reads inside a folded address

    The allocator counts the flight and the access separately. The
    access pays for erasing the intermediate pointer, so a read by the
    flight still prevents the allocator from erasing its operand. *)
Section Fold.
Variables (i j : Z) (d : name) (o : op) (args : list flight_arg).
Variables (lw : flight_lower) (ck : check_kind) (a : access).
Let item := EFlightFused i j d o args lw ck a.
Let first := PInst (FPlain (Flight d o args lw)).
Let second := PInst (FFused (Check 0 (ck_size ck) (if ck_write ck then Write else Read) (ck_align ck)) a).

Lemma components reads u p v q : try_fuse_flight reads u p v q = Some item ->
  p = first /\ q = second /\ access_place a = AtValue (Tmp d).
Proof.
  unfold try_fuse_flight,item. intro E. repeat match type of E with
  | (if ?x && ?y then _ else _) = _ => destruct (x && y) eqn:Guard
  | (match ?v with _ => _ end) = _ => destruct v
  end; try discriminate. injection E; intros; subst.
  repeat rewrite andb_true_iff in Guard. destruct Guard as [[[Addr _] _] _].
  destruct (access_place a) as [[x| |]|] eqn:Place; try discriminate.
  apply name_eqb_true in Addr. subst x. unfold second. destruct r; repeat split.
Qed.

Lemma selected reads pis idx acc es n : build_einsts_rev reads idx pis acc = es ++ acc ->
  In item es -> In first pis /\ In second pis /\ access_place a = AtValue (Tmp d) /\
  (In n (pinst_uses first) \/ (n <> d /\ In n (pinst_uses second)) ->
    hidden n reads (flat_map pinst_defs pis) (flat_map einst_defs es)
      (total n pinst_uses pis) (1 + total n plain_uses es)).
Proof.
  remember (List.length pis) as fuel. assert (Bound : (List.length pis <= fuel)%nat) by lia. clear Heqfuel.
  revert pis idx acc es Bound. induction fuel as [|fuel IH]; intros [|p [|q rest]] idx acc es Bound Run Here;
    cbn [List.length] in Bound; try lia.
  1,2: change ([] ++ acc = es ++ acc) in Run; apply app_inv_tail in Run; subst; contradiction.
  - change ([EPlain idx p] ++ acc = es ++ acc) in Run. apply app_inv_tail in Run. subst es.
    destruct Here as [Bad|[]]. discriminate.
  - cbn [build_einsts_rev] in Run. destruct (try_fuse_flight _ _ _ _ _) as [e|] eqn:Fuse.
    + destruct (expanded n reads rest (idx+2) (e::acc)) as (xs & Eq & _ & Small & Kept).
      rewrite Eq in Run. change (xs ++ [e] ++ acc = es ++ acc) in Run. rewrite app_assoc in Run.
      apply app_inv_tail in Run. subst es. apply in_app_iff in Here.
      destruct (flight_cost n _ _ _ _ _ _ Fuse) as (Empty & _ & Pair & Gone).
      unfold hidden. rewrite flat_map_app, <- total_rev with (xs:=xs ++ [e]),rev_app_distr.
      cbn [rev app total flat_map]. rewrite total_rev,Empty,app_nil_r,app_assoc. change (cost n []) with 0.
      rewrite !in_app_iff. rewrite in_app_iff in Gone.
      destruct Here as [H|[E|[]]].
      * destruct (IH rest (idx+2) _ _ ltac:(lia) Eq H) as (F & S & P & More).
        split; [right; now right|]. split; [right; now right|]. split; [exact P|].
        intro Use. destruct (More Use) as [Size Keep]. split; [lia|].
        intros [[D|D]|D]; [destruct (Gone (or_introl D))|destruct (Gone (or_intror D))|destruct (Keep D)]; intuition lia.
      * subst e. destruct (components _ _ _ _ _ Fuse) as [-> [-> Place]].
        split; [now left|]. split; [right; now left|]. split; [exact Place|].
        pose proof (cost_nonnegative n (pinst_uses first)). pose proof (cost_nonnegative n (pinst_uses second)).
        assert (Read : In d (pinst_uses second)).
        { change (In d (access_uses a)). destruct a; cbn [access_place] in Place; subst;
            cbn [access_uses]; try apply in_or_app; cbn; auto. }
        intros Use. assert (One : cost n (pinst_uses first) + cost n (pinst_uses second) >= 1).
        { destruct Use as [U|[_ U]]; rewrite (cost_use _ _ U); lia. }
        split; [lia|]. intros [[D|D]|D]; [|left; now right|destruct (Kept D); intuition lia].
        destruct (Gone (or_introl D)) as [K|[Single _]]; [left; now right|]. right. split; [exact Single|].
        destruct D as [D|[]]. change (d = n) in D. subst n. destruct Use as [U|[Bad _]]; [|contradiction].
        rewrite (cost_use _ _ Read), (cost_use _ _ U). lia.
    + destruct (expanded n reads (q::rest) (idx+1) (EPlain idx p::acc)) as (xs & Eq & _).
      pose proof (IH (q::rest) (idx+1) _ _ ltac:(cbn; lia) Eq) as Next.
      cbn [build_einsts_rev] in Eq. rewrite Eq in Run.
      change (xs ++ [EPlain idx p] ++ acc = es ++ acc) in Run. rewrite app_assoc in Run.
      apply app_inv_tail in Run. subst es. apply in_app_iff in Here as [H|[Bad|[]]]; [|discriminate].
      destruct (Next H) as (F & S & P & More). split; [now right|]. split; [now right|]. split; [exact P|].
      intro Use. destruct (More Use) as [Size Keep]. unfold hidden. rewrite flat_map_app.
      rewrite <- total_rev with (xs:=xs ++ [_]),rev_app_distr.
      cbn [rev app total flat_map plain_uses einst_defs] in Size,Keep |- *. rewrite total_rev,app_nil_r.
      rewrite !in_app_iff. split; [lia|]. intros [D|D]; [auto|]. rewrite in_app_iff in Keep. destruct (Keep D); intuition lia.
Qed.

Lemma folded pl eb : In eb (allocated_blocks pl) -> In item (eb_insts eb) ->
  exists pb, In pb (pl_blocks pl) /\ In first (pb_insts pb) /\ In second (pb_insts pb) /\
    access_place a = AtValue (Tmp d) /\ forall n,
      In n (pinst_uses first) \/ (n <> d /\ In n (pinst_uses second)) ->
      In n (flat_map before_defs (pl_blocks pl)) -> In n (flat_map after_defs (allocated_blocks pl)).
Proof.
  rewrite allocated_blocks_map. intros B. apply in_map_iff in B as (pb & <- & Block).
  set (reads := plan_read_counts_acc (pl_blocks pl) nm_empty). intro I.
  destruct (expanded d reads (pb_insts pb) 0 []) as (es & Run & _).
  pose proof (branch_charge d reads pb) as [Sub _]. rewrite Run,app_nil_r in Sub.
  apply in_rev in I. specialize (Sub _ I). pose proof (fun n => selected _ _ _ _ _ n Run Sub) as S.
  destruct (S d) as (F & G & P & _). exists pb. repeat split; try assumption.
  intros n Use. unfold reads. rewrite <- allocated_blocks_map. apply (SelectFusedChecks.charge _ _ _ Block).
  intro m. destruct (proj2 (proj2 (proj2 (S n))) Use) as [Size Gone].
  pose proof (branch_charge n reads pb) as Branch. rewrite Run,app_nil_r in Branch.
  destruct Branch as (_ & Less & Keep). rewrite total_rev in Less,Keep.
  pose proof (total_nonnegative n plain_uses (eb_insts (build_eblock reads pb))).
  pose proof (phi_count n (pb_phis pb) m).
  pose proof (inst_count n (pb_insts pb) (count_phis_reads (pb_phis pb) m)).
  pose proof (bumps n (pjump_uses (pb_jump pb)) (count_pinsts_reads (pb_insts pb) (count_phis_reads (pb_phis pb) m))).
  unfold before_defs,after_defs. cbn [plan_read_counts_acc]. fold reads. split; [lia|].
  intro Def. destruct (Gone Def) as [Seen|Lost]; [|right; lia].
  destruct (Keep Seen) as [Kept|Lost]; [|right; lia]. left.
  apply in_flat_map in Kept as (e & Here & D). apply in_flat_map. exists e. now rewrite in_rev.
Qed.
End Fold.

(** ## The frame and the access handler

    The emitter reserves space for the thread pointer and the frame
    origin even when the function does not link a frame on entry.
    Every check also contributes its kind to the handler table. *)
Lemma handler x pb pi n r al : In pb (pl_blocks (lowered x)) -> In pi (pb_insts pb) ->
  inst_check_kind pi = Some (mkKind n (rights_write r) al) -> has_kind x n r al = true.
Proof.
  intros B I K. apply existsb_exists. eexists. split; [exact (Amd64EmitKinds.plan_handler _ _ _ _ B I K)|].
  cbn [ck_size ck_write ck_align]. now rewrite !Z.eqb_refl,Bool.eqb_reflx.
Qed.

Lemma located rc p : SelectLet.has_location rc p = true -> exists h, locate rc (Tmp p) = Some h.
Proof.
  unfold SelectLet.has_location,locate. destruct (nm_find _ _); [eauto|].
  destruct (slot _ _); [intros; eexists; reflexivity|discriminate].
Qed.

Lemma argument f k n : (k = P \/ k = L) -> valid_use (temp_defs f) k (Tmp n) = true ->
  In (n,k) (temp_defs f).
Proof.
  intros Class. unfold valid_use. destruct (lookup _ _) as [h|] eqn:E; [|discriminate].
  destruct (lookup_some_in _ _ _ _ E) as (q & Name & Input). apply name_eqb_true in Name. subst q.
  destruct Class as [-> | ->]; destruct h; discriminate || auto.
Qed.

Section Layout.
Context (md : Syntax.module) (sy : symbols) (x : plan_item).
Let f := fn x.
Let pl := lowered x.
Let rc := context x.
Hypothesis V : valid md = Some true.
Hypothesis M : In (IFunc f) md.
Hypothesis Low : lower_function sy f = Some pl.
Hypothesis C : allocated_context sy f pl = Some rc.

Lemma linked : SelectPanic.link_ok rc = true.
Proof.
  pose proof (SelectPollLayout.ready _ _ _ _ _ V M Low C) as Ready.
  destruct Ready as [Bounds Aligned Words Thread _ _ _ _ _ _].
  destruct (Words _ _ Thread) as [Range Align]. unfold SelectPanic.link_ok.
  destruct (rc_framed rc); [reflexivity|]. rewrite Thread.
  unfold SelectInstall.slot_test,SelectRep.depth. rewrite !andb_true_iff,!Z.leb_le,!Z.eqb_eq. lia.
Qed.

Lemma plain eb idx c a n h : In eb (allocated_blocks pl) ->
  In (EPlain idx (PInst (FFused c a))) (eb_insts eb) -> In n (access_uses a) ->
  In (n,h) (temp_defs f) -> proof_class h = false -> In n (materialized f (allocated_blocks pl)).
Proof.
  intros B I U D H. pose proof (retained_definition n _ _ _ _ B I U) as Keep.
  rewrite allocated_blocks_map in B. apply in_map_iff in B as (pb & <- & Block).
  exact (SelectFusedChecks.material_input _ _ _ _ _ _ _ Low Block
    (proj1 (block_bound n _ pb nm_empty) idx _ I) U Keep (LocatedBindings.inventory_in _ _ D) H).
Qed.

Lemma address p delta : Amd64Frame.frame_encodable (rc_cx rc) ->
  In (p,P) (temp_defs f) -> In p (materialized f (allocated_blocks pl)) ->
  (match delta with
   | Some (_,Tmp n) => In (n,L) (temp_defs f) /\ In n (materialized f (allocated_blocks pl))
   | Some (_,Global _) => False | _ => True end) ->
  base_ok rc p delta = true /\ access_offset_ok x delta = true /\
  temp x p P = true /\ kept x p = true /\ exists off, slot (rc_cx rc) (KLower (KTmp p)) = Some off.
Proof.
  intros Frame Def Live Arg. destruct (SelectJumpInput.home md sy x V M Low C _ _ Def eq_refl Live) as [Word Root].
  destruct (SelectAddressItems.home _ _ _ Word) as (K & T & L). specialize (Root eq_refl).
  unfold root_slot in Root. destruct (pm_lower _ _) eqn:At; try discriminate.
  assert (Slot : exists off, slot (rc_cx rc) (KLower (KTmp p)) = Some off)
    by (eexists; exact (proj2 (LocatedSharedCaps.lower_slot_home _ _ _ _ _ At))).
  unfold base_ok. unfold rc. rewrite L. destruct delta as [[t y]|]; [|auto].
  destruct (located _ _ L) as (src & S). rewrite S.
  assert (Y : access_offset_ok x (Some (t,y)) = true /\ exists q, locate rc y = Some q).
  { destruct y as [n|z|]; [|split; [reflexivity|eexists; reflexivity]|contradiction].
    destruct Arg as [D H]. destruct (SelectAddressItems.home _ _ _
      (proj1 (SelectJumpInput.home md sy x V M Low C _ _ D eq_refl H))) as (Kn & Tn & Ln).
    split; [cbn [access_offset_ok]; rewrite Kn,Ln,!andb_true_r; exact Tn|now apply located]. }
  destruct Y as [Ok [q Q]]. unfold rc in Q. rewrite Q.
  rewrite (offset _ _ _ _ _ _ (SelectCopyItems.displacement md sy x V M Low C Frame) S Q). auto.
Qed.
End Layout.
