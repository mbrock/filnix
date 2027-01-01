(** A load and a store use the same pointer, offset and failure
    handler. We recover these inputs before considering which value
    crosses the memory boundary. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Asm Plan Fuse Abi Layout Emit EmitOps EmitInst Regs Amd64Survives
  Amd64StaticUsesLines Amd64EmitAllocation Amd64Lowering Amd64Compiled Located LocatedAllocation
  SelectDriver SelectLayout SelectWindows SelectOperands SelectAccessSource SelectLoadForm
  SelectAccessStep SelectAccessPath SelectOffset SelectAccessItems.
From Backend Require SelectFusedChecks SelectAccessOrigin Amd64FullCheck LocatedBindings Amd64Frame.
Import ListNotations.
Local Open Scope Z_scope.

Inductive form (p : name) (n : Z) (r : rights) (al : Z) (a : access) :
    name -> name -> option (adjustment * value) -> option bound -> einst -> Prop :=
| direct i side : form p n r al a p p None side
    (EPlain i (PInst (FFused (Amd64Access.aligned_check side n r al) a)))
| indexed i j ptr t y donor : (t = Unchanged -> donor = p) -> form p n r al a donor ptr (Some (t,y)) None
    (EFlightFused i j ptr (adjust_op t) (index_args p t y) (LowerOf (Tmp donor)) (mkKind n (rights_write r) al) a).

Lemma used a p : access_place a = AtValue (Tmp p) -> In p (access_uses a).
Proof. destruct a; cbn [access_place]; intros ->; cbn [access_uses]; try apply in_or_app; cbn; auto. Qed.

Lemma selected_source e p donor ptr delta side n r al a xs : form p n r al a donor ptr delta side e ->
  access_place a = AtValue (Tmp ptr) -> selected_chunk xs e ->
  exists q old raw, xs = prefix_from p donor ptr delta ++ [prepared_guard q (Tmp ptr) side n r al old;raw] /\
    proven_access Heap raw q (AtValue (Tmp ptr)) = Some a.
Proof.
  intros Shape Place Pick. destruct (selected_check xs e (prefix_from p donor ptr delta) _ side n r al a Pick Place
    ltac:(destruct Shape; repeat split)) as (q & old & raw & Eq & Ac & _). now exists q,old,raw.
Qed.

Definition inputs x p ptr delta n r al :=
  base_ok (context x) p delta = true /\ access_offset_ok x delta = true /\
  temp x p P = true /\ kept x p = true /\ (exists off, slot (rc_cx (context x)) (KLower (KTmp p)) = Some off) /\
  SelectPanic.link_ok (context x) = true /\ has_kind x n r al = true /\
  match delta with Some _ => temp x ptr P = true /\ kept x ptr = false | None => p = ptr end.

Section File.
Context (md : Syntax.module) (sy : symbols) (x : plan_item).
Let f := fn x.
Let pl := lowered x.
Hypothesis V : valid md = Some true.
Hypothesis M : In (IFunc f) md.
Hypothesis Low : lower_function sy f = Some pl.
Hypothesis C : allocated_context sy f pl = Some (context x).
Hypothesis Frame : Amd64Frame.frame_encodable (rc_cx (context x)).

(** The address can come from a different temporary than the one
    that supplies the lower. In particular a copy reads the bits as
    a long and the donor as a pointer. *)
Lemma operands eb e p donor ptr delta side n r al a b pre post q old raw :
  In eb (allocated_blocks pl) -> In e (eb_insts eb) -> form p n r al a donor ptr delta side e ->
  access_place a = AtValue (Tmp ptr) -> In b (fn_blocks f) ->
  prepared_insts (b_insts b) = pre ++ (prefix_from p donor ptr delta ++ [prepared_guard q (Tmp ptr) side n r al old;raw]) ++ post ->
  valid_use (temp_defs f) P (Tmp ptr) = true ->
  (delta <> None -> ~ In ptr (materialized f (allocated_blocks pl))) ->
  inputs x p ptr delta n r al /\ supplies_lower x p donor delta.
Proof.
  intros B I Shape Place Block Body Use Missing. pose proof (linked md sy x V M Low C) as Link.
  destruct Shape as [i side|i j ptr t y donor CopyOnly].
  - pose proof (argument _ _ _ (or_introl eq_refl) Use) as Def.
    pose proof (plain sy x Low _ _ _ _ _ _ B I (used _ _ Place) Def eq_refl) as Live.
    destruct (address md sy x V M Low C p None Frame Def Live Logic.I) as (Base & Off & T & K & Slot).
    rewrite allocated_blocks_map in B. apply in_map_iff in B as (pb & <- & PB).
    pose proof (proj1 (block_bound p _ pb nm_empty) _ _ I) as PI.
    assert (Kind : has_kind x n r al = true) by (eapply handler; [exact PB|exact PI|destruct side; reflexivity]).
    unfold inputs. repeat split; assumption.
  - destruct (folded _ _ _ _ _ _ _ _ _ _ B I) as (pb & PB & Flight & Access & _ & Keep).
    assert (Kind : has_kind x n r al = true) by (eapply handler; [exact PB|exact Access|destruct r; reflexivity]).
    set (op := access_flight_from p donor ptr (t,y)).
    assert (At : In op (b_insts b)).
    { apply Amd64FullCheck.prepared_member; [rewrite Body; apply in_or_app; right; now left|discriminate]. }
    pose proof (validated_inst _ _ _ _ V M Block At) as Valid.
    assert (Uses : valid_use (temp_defs f) P (Tmp p) = true /\ valid_use (temp_defs f) L y = true).
    { unfold op,access_flight_from in Valid. destruct t; try rewrite (CopyOnly eq_refl) in Valid;
        cbn [fst snd adjust_op index_args valid_inst forallb] in Valid;
        repeat rewrite andb_true_iff in Valid; tauto. }
    assert (Live : forall v h, In v (inst_uses op) -> In (v,h) (temp_defs f) -> proof_class h = false ->
        In v (materialized f (allocated_blocks pl))).
    { intros v h U D H. exact (SelectFusedChecks.material_input _ _ _ _ _ _ _ Low PB Flight U
        (Keep v (or_introl U)) (LocatedBindings.inventory_in _ _ D) H). }
    pose proof (argument _ _ _ (or_introl eq_refl) (proj1 Uses)) as Def.
    assert (Read : In p (inst_uses op)).
    { unfold op,access_flight_from. destruct t; [now left|now left|]. rewrite (CopyOnly eq_refl). destruct y; cbn; auto. }
    assert (Authority : donor_ok x donor = true).
    { assert (Donor : valid_use (temp_defs f) P (Tmp donor) = true).
      { unfold op,access_flight_from in Valid. destruct t; cbn [fst snd adjust_op index_args valid_inst forallb] in Valid;
          repeat rewrite andb_true_iff in Valid; tauto. }
      pose proof (argument _ _ _ (or_introl eq_refl) Donor) as D.
      assert (U : In donor (inst_uses op)) by (unfold op,access_flight_from; destruct t,y; cbn; auto).
      destruct (address md sy x V M Low C donor None Frame D (Live _ _ U D eq_refl) Logic.I)
        as (_ & _ & T & K & off & Slot). unfold donor_ok. now rewrite T,K,Slot. }
    pose proof (address md sy x V M Low C p (Some (t,y)) Frame Def (Live _ _ Read Def eq_refl)) as Addr.
    assert (Ready : base_ok (context x) p (Some (t,y)) = true /\ access_offset_ok x (Some (t,y)) = true /\
      temp x p P = true /\ kept x p = true /\ exists off, slot (rc_cx (context x)) (KLower (KTmp p)) = Some off).
    { apply Addr. destruct y as [v|z|]; [|exact Logic.I|discriminate (proj2 Uses)].
      pose proof (argument _ _ _ (or_intror eq_refl) (proj2 Uses)) as D. split; [exact D|].
      eapply Live; [unfold op,access_flight_from; destruct t; cbn; auto|exact D|reflexivity]. }
    split; [|destruct t; [exact Authority|exact Authority|now apply CopyOnly]].
    destruct Ready as (Base & Off & T & K & Slot). unfold inputs. repeat split; try assumption.
    + apply existsb_exists. exists (ptr,P). split; [apply LocatedBindings.inventory_in; exact (argument _ _ _ (or_introl eq_refl) Use)|].
      cbn [fst snd]. now rewrite (proj2 (name_eqb_true _ _) eq_refl).
    + unfold kept,has_home. destruct (existsb _ _) eqn:Has; [|reflexivity].
      apply existsb_exists in Has as (v & D & Same). apply name_eqb_true in Same. subst v.
      exfalso. exact (Missing ltac:(discriminate) D).
Qed.

(** The same rule gives a store its write permission and gives both
    operations the class information for the raw instruction. *)
Theorem transfer eb e p donor ptr delta side n r al a raw kind need :
  In eb (allocated_blocks pl) -> In e (eb_insts eb) -> form p n r al a donor ptr delta side e ->
  access_place a = AtValue (Tmp ptr) ->
  (forall q i, proven_access Heap i q (AtValue (Tmp ptr)) = Some a -> i = raw q) ->
  (forall q, Validate.raw_access (raw q) = Some (q,kind,0,need)) ->
  (inputs x p ptr delta n r al /\ supplies_lower x p donor delta) /\ fst (access_size_align kind) <= n /\ rights_allow r need = true /\
  exists b q, In b (fn_blocks f) /\ In (raw q) (b_insts b) /\ valid_inst md (temp_defs f) (raw q) = true.
Proof.
  intros B I Shape Place Raw Kind.
  destruct (SelectAccessOrigin.source _ _ _ _ _ _ V M Low B I) as (b & pre & xs & post & Block & Body & Pick & Gone).
  destruct (selected_source _ _ _ _ _ _ _ _ _ _ _ Shape Place Pick) as (q & old & i & -> & Ac).
  specialize (Raw _ _ Ac). subst i.
  assert (At : In (raw q) (b_insts b)).
  { apply Amd64FullCheck.prepared_member.
    - rewrite Body. apply in_or_app. right. apply in_or_app. left. apply in_or_app. right. right. now left.
    - intros d lo hi s align args Eq. specialize (Kind q). rewrite Eq in Kind. discriminate. }
  pose proof (operands _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B I Shape Place Block Body) as Ready.
  rewrite <- app_assoc,app_assoc with (l:=pre) in Body.
  destruct (SelectAccessOrigin.span _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V M Block Body (Kind q)) as (Use & Bound & Permit).
  split; [apply Ready; [exact Use|]|split; [exact Bound|split; [exact Permit|exists b,q; repeat split; eauto using validated_inst]]].
  destruct Shape; [contradiction|]. intros _. eapply Gone; [reflexivity|].
  cbn [einst_defs SelectFusedChecks.names flat_map inst_temp_defs app map fst prefix_from prepared_guard].
  rewrite (SelectFusedChecks.access _ _ _ _ _ Ac),app_nil_r. apply incl_tl,incl_refl.
Qed.
End File.
