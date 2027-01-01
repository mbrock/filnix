(** A reused load or store reads the original pointer even when the
    IR reads only the result of an earlier [[check]]. The allocator
    gives the pointer both an address and a [[lower]]. The selector
    still checks whether those homes retain their contents. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance Evidence.
From Backend Require Import Asm Plan Fuse Abi Layout Emit EmitOps EmitInst Regs Amd64Survives
  Amd64StaticUsesLines Amd64EmitAllocation Amd64Lowering Amd64Compiled Amd64Word
  Located LocatedAllocation SelectDriver SelectLayout SelectWindows SelectAccessSource
  SelectLoadForm SelectStoreForm SelectForwardUse SelectForwardForm SelectOperands.
From Backend Require SelectAccessItems SelectAccessInputs SelectAccessOrigin SelectLoadItems
  SelectStoreItems SelectPointerForm SelectJumpInput SelectAddressItems SelectFusedChecks
  LocatedBindings LocatedForward LocatedSlots Amd64AllocatedDestination Amd64FullCheck
  SelectObligations LocatedFrameDemand SelectForwardWindow SelectPointerCopyItems SelectForwardAddress.
Import ListNotations.
Local Open Scope Z_scope.

Lemma checked_pointer md f p q : valid md = Some true -> In (IFunc f) md ->
  LocatedForward.source f q p = true -> In (p,P) (temp_defs f) /\ In (q,A) (temp_defs f).
Proof.
  intros V M. unfold LocatedForward.source. cbv zeta.
  destruct (lookup q _) as [[|ph|i]|] eqn:At; try discriminate.
  destruct (check_fact i) as [fa|] eqn:Fact; [|discriminate].
  destruct (f_p fa) as [n| |] eqn:Arg; try discriminate.
  rewrite !andb_true_iff. intros [[Name Eq] _]. apply name_eqb_true in Eq,Name. subst n.
  apply lookup_some_in in At as (a & _ & Def). apply filter_In in Def as [Def _].
  apply in_app_or in Def as [Bad|Def]; [apply in_map_iff in Bad as (? & E & _); discriminate|].
  apply in_flat_map in Def as (b & B & Def). apply in_app_or in Def as [Bad|Def].
  { apply in_map_iff in Bad as ([] & E & _). discriminate. }
  apply in_flat_map in Def as (inst & I & Def). apply in_map_iff in Def as (? & E & _).
  injection E as _ ->. pose proof (validated_inst _ _ _ _ V M B I) as Good.
  split.
  2: { apply in_or_app. right. apply in_flat_map. exists b. split; [exact B|]. apply in_or_app. right.
    apply in_flat_map. exists i. split; [exact I|]. rewrite <- Name.
    destruct i; try discriminate Fact. destruct k; try discriminate Fact. destruct o; try discriminate Fact.
    all: destruct args as [|u [|v [|w [|z rest]]]]; try discriminate Fact; injection Fact as <-; now left. }
  apply SelectAccessItems.argument; [now left|].
  destruct i; try discriminate Fact. destruct k; try discriminate Fact. destruct o; try discriminate Fact.
  all: destruct args as [|u [|v [|w [|z rest]]]]; try discriminate Fact; injection Fact as <-;
    cbn [f_p] in Arg; subst; cbn [valid_inst op_arg_classes combine forallb fst snd] in Good;
    repeat rewrite andb_true_iff in Good; tauto.
Qed.

Lemma pointer md x p : valid md = Some true -> In (IFunc (fn x)) md ->
  same_source x p = true -> In (p,P) (temp_defs (fn x)).
Proof.
  intros V M. unfold same_source. repeat match goal with
  | |- (match ?v with _ => _ end) = _ -> _ => destruct v; try discriminate end.
  rewrite andb_true_iff. intros [S _]. exact (proj1 (checked_pointer _ _ _ _ V M S)).
Qed.

Lemma displacement xs idx a : selected_chunk xs (EPlain idx (PInst (FReused a))) ->
  fits_signed S32 (access_offset a) = true.
Proof.
  intro Pick. inversion Pick as [ys i pi Plan|ys zs reads i pi qi e First Second FlightOK]; subst.
  2: { unfold try_fuse_flight in FlightOK. repeat match type of FlightOK with
    | (match ?v with _ => _ end) = _ => destruct v end; discriminate. }
  destruct Plan as (fi & sy & payload & reads & F & L).
  assert (Fi : fi = FReused a).
  { unfold lower_inst in L. repeat match type of L with
    | (match ?v with _ => _ end) = _ => destruct v end; try discriminate; injection L as <-; reflexivity. }
  subst fi. inversion F as [single pr src rest fi take Step]; subst.
  unfold fused_step in Step. match type of Step with
  | (match ?found with _ => _ end) = _ => destruct found as [[[q offset] ptr]|] eqn:Found end.
  2: { unfold fused_inst in Step. repeat match type of Step with
    | (if not_emitted ?v then _ else _) = _ => destruct (not_emitted v)
    | (match proven_access ?s ?j ?q ?v with _ => _ end) = _ => destruct (proven_access s j q v)
    | (match ?v with _ => _ end) = _ => destruct v end; discriminate. }
  destruct (_ && _) eqn:Fit in Step; [|discriminate].
  destruct (proven_access _ _ _ _) as [acc|] eqn:Access in Step; [|discriminate]. injection Step as -> <-.
  destruct (reusable src) as [[u z]|] eqn:R in Found; [|discriminate].
  destruct (nm_find _ _) in Found; [|destruct (nm_find _ _) in Found; [|discriminate]];
    injection Found as <- <- <-.
  all: assert (Same : access_offset a = z).
  all: try solve [unfold proven_access in Access; repeat match type of Access with
    | (if ?b then _ else _) = _ => destruct b
    | (match ?v with _ => _ end) = _ => destruct v end; try discriminate;
    injection Access as <-; cbn [reusable] in R; try destruct (effects_eqb _ _) in R; congruence || (injection R as _ <-; reflexivity)].
  all: rewrite Same; apply fits_signed_iff; change (size_modulus S32 / 2) with 2147483648;
    rewrite andb_true_iff,!Z.leb_le in Fit; lia.
Qed.
Section File.
Context (md : Syntax.module) (sy : symbols) (x : plan_item).
Let f := fn x.
Let pl := lowered x.
Let rc := context x.
Hypothesis V : valid md = Some true.
Hypothesis M : In (IFunc f) md.
Hypothesis Low : lower_function sy f = Some pl.
Hypothesis C : allocated_context sy f pl = Some rc.
Variables (eb : eblock) (idx : Z).
Hypothesis B : In eb (allocated_blocks pl).

Lemma input a n k : In (EPlain idx (PInst (FReused a))) (eb_insts eb) ->
  In n (access_uses a) -> In (n,k) (temp_defs f) -> proof_class k = false ->
  kept x n = true /\ temp x n k = true /\ SelectLet.has_location rc n = true.
Proof.
  intros I U D H. apply SelectAddressItems.home. refine (proj1 (SelectJumpInput.home md sy x V M Low C _ _ D H _)).
  pose proof (retained_definition n _ _ _ _ B I U) as Keep.
  pose proof B as Block. rewrite allocated_blocks_map in Block. apply in_map_iff in Block as (pb & <- & PB).
  exact (SelectFusedChecks.material_input _ _ _ _ _ _ _ Low PB
    (proj1 (block_bound n _ pb nm_empty) idx _ I) U Keep (LocatedBindings.inventory_in _ _ D) H).
Qed.

Lemma access a p : In (EPlain idx (PInst (FReused a))) (eb_insts eb) ->
  access_place a = AtValue (Tmp p) -> same_source x p = true ->
  forward_base x p (access_offset a) = true /\ exists b q raw,
    In b (fn_blocks f) /\ In raw (b_insts b) /\ proven_access Heap raw q (AtValue (Tmp p)) = Some a.
Proof.
  intros I Place Source. pose proof (pointer _ _ _ V M Source) as D.
  destruct (input _ _ _ I (SelectAccessInputs.used _ _ Place) D eq_refl) as (K & T & Loc).
  destruct (Amd64AllocatedDestination.selected_pointer_root _ _ _ _ _ _ V M Low
    (LocatedSlots.slot_context _ _ _ _ C) D) as (_ & root & Slot & _).
  destruct (SelectAccessOrigin.source _ _ _ _ _ _ V M Low B I) as (b & pre & xs & post & Block & Body & Pick & _).
  split.
  - unfold forward_base. fold rc. now rewrite Slot,(displacement _ _ _ Pick),T,K,Source,Loc.
  - destruct (reused_raw _ _ _ _ Pick Place) as (q & raw & -> & Proof).
    exists b,q,raw. split; [exact Block|]. split; [|exact Proof].
    apply Amd64FullCheck.prepared_member; [rewrite Body; apply in_or_app; right; now left|].
    intros u lo hi r al args ->. discriminate.
Qed.

Lemma result a b d k o args : In (EPlain idx (PInst (FReused a))) (eb_insts eb) ->
  In b (fn_blocks f) -> In (Let d k o args) (b_insts b) -> In d (map fst (access_defs a)) ->
  proof_class k = false -> In (d,k) (temp_defs f) /\ kept x d = true /\ temp x d k = true /\
  SelectLet.has_location rc d = true.
Proof.
  intros I Block At Writes Class.
  assert (Def : In (d,k) (temp_defs f)).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [exact Block|]. apply in_or_app. right.
    apply in_flat_map. eexists. split; [exact At|now left]. }
  assert (Live : In d (materialized f (allocated_blocks pl))).
  { apply in_or_app. right. apply in_flat_map. exists eb. split; [exact B|]. apply in_or_app. right.
    apply in_flat_map. eexists. split; [exact I|exact Writes]. }
  split; [exact Def|]. exact (SelectAddressItems.home _ _ _ (proj1 (SelectJumpInput.home md sy x V M Low C _ _ Def Class Live))).
Qed.

Lemma read d k t off p : In (EPlain idx (PInst (FReused (ALoad d k t off (AtValue (Tmp p)))))) (eb_insts eb) ->
  t <> LdX -> same_source x p = true -> forward_item x (EPlain idx (PInst (FReused (ALoad d k t off (AtValue (Tmp p)))))) = true.
Proof.
  intros I Small Source. destruct (access _ _ I eq_refl Source) as (Base & b & q & raw & Block & At & A).
  apply load_source in A. subst raw. pose proof (validated_inst _ _ _ _ V M Block At) as Valid.
  assert (Good : op_result_ok (RawLoad t 0) k = true).
  { destruct k; cbn [valid_inst] in Valid; repeat rewrite andb_true_iff in Valid; tauto. }
  destruct (SelectLoadItems.scalar _ _ Small Good) as (Class & z & Size & _).
  destruct (result _ _ _ _ _ _ I Block At (or_introl eq_refl) Class) as (_ & K & T & Loc).
  cbn [access_offset] in Base. cbn [forward_item]. fold rc. now rewrite Size,Loc,T,K,Base.
Qed.

Lemma pair d off p : let e := EPlain idx (PInst (FReused (ALoadPointer d off load_effects (AtValue (Tmp p))))) in
  In e (eb_insts eb) -> same_source x p = true -> forward_item x e = true.
Proof.
  intros e I Source. destruct (access _ _ I eq_refl Source) as (Base & b & q & raw & Block & At & A).
  apply SelectPointerForm.pointer_source in A. subst raw.
  destruct (result _ _ _ _ _ _ I Block At (or_introl eq_refl) eq_refl) as (D & K & T & Loc).
  destruct (Amd64AllocatedDestination.selected_pointer_root _ _ _ _ _ _ V M Low
    (LocatedSlots.slot_context _ _ _ _ C) D) as (Class & dest & Slot & Apart).
  assert (Addr : SelectAllocForm.address_ok rc d dest = true).
  { unfold SelectAllocForm.address_ok,SelectLet.has_location in *. destruct (nm_find d (rc_reg rc)); [reflexivity|].
    destruct (slot _ (KTmp d)) eqn:S; [|discriminate]. apply negb_true_iff,Z.eqb_neq. intros ->. now apply (Apart d). }
  cbn [access_offset] in Base. cbn [e forward_item load_effects]. fold rc. unfold temp_is_w.
  now rewrite Slot,Addr,Class,T,K,Base.
Qed.

Lemma write w off v p : let e := EPlain idx (PInst (FReused (AStore w off v (AtValue (Tmp p))))) in
  In e (eb_insts eb) -> w <> Wx -> same_source x p = true -> forward_item x e = true.
Proof.
  intros e I Small Source. destruct (access _ _ I eq_refl Source) as (Base & b & q & raw & Block & At & A).
  apply store_source in A. subst raw. pose proof (validated_inst _ _ _ _ V M Block At) as Valid.
  change (valid_inst md (temp_defs f) (RawStore w 0 v (Tmp q)) = true) in Valid.
  destruct (SelectStoreItems.scalar _ _ _ _ _ Small Valid) as (z & k & Size & Class & _ & Use & Width).
  cbn [access_offset] in Base. cbn [e forward_item]. rewrite Size,Class,Base,(SelectAccessItems.linked md sy x V M Low C).
  rewrite andb_true_l,andb_true_r. destruct v as [v| |]; [|reflexivity|discriminate].
  destruct (SelectStoreItems.payload_class _ _ _ Width Use) as (h & D & H & _ & Kind).
  destruct (input _ _ _ I (or_introl eq_refl) D H) as (K & T & Loc).
  cbn [store_value]. fold rc. rewrite K,Loc,!andb_true_r. destruct Kind as [->|[-> ->]];
    rewrite T; [reflexivity|apply orb_true_iff; right; reflexivity].
Qed.
End File.
(** The earlier check defines a proof name. It never occupies a register
    or a stack slot. Only the scan for intervening writes remains. *)
Lemma held md x b eb off p q : valid md = Some true -> In (IFunc (fn x)) md ->
  LocatedForward.source (fn x) q p = true ->
  let pm := allocated_placement (fn x) (lowered x) (context x) in
  held_source x b eb off p q = SelectForwardWindow.checked_since pm p q
    (SelectForwardWindow.incoming_check pm (fn x) (b_label b) p q)
    (rev (firstn (preceding (firstn off (eb_insts eb))) (filter unlocated (b_insts b)))).
Proof.
  intros V M S pm. pose proof (LocatedBindings.inventory_in _ _ (proj2 (checked_pointer _ _ _ _ V M S))) as D.
  assert (T : temp x q A = true).
  { apply existsb_exists. exists (q,A). split; [exact D|]. cbn [fst snd]. now rewrite (proj2 (name_eqb_true _ _) eq_refl). }
  unfold held_source. rewrite T. destruct (kept x q) eqn:K; [|reflexivity].
  exfalso. exact (LocatedFrameDemand.proof_absent _ _ _ A (valid_function_temps _ _ V M) K (or_introl eq_refl) D).
Qed.

Definition remaining (live : name -> bool) e := match e with
  | EPlain _ (PInst (FReused (ALoad _ _ t _ (AtValue (Tmp p))))) => SelectLoadItems.scalar_type t && live p
  | EPlain _ (PInst (FReused (AStore w _ _ (AtValue (Tmp p))))) => SelectStoreItems.scalar_width w && live p
  | EPlain _ (PInst (FReused (ALoadPointer _ _ [AuxRead;LowerResolve;AddressRead] (AtValue (Tmp p))))) => live p
  | _ => false end.

Lemma reduced md sy x eb e : valid md = Some true -> In (IFunc (fn x)) md ->
  lower_function sy (fn x) = Some (lowered x) -> allocated_context sy (fn x) (lowered x) = Some (context x) ->
  In eb (allocated_blocks (lowered x)) -> In e (eb_insts eb) ->
  (forward_item x e = true <-> remaining (same_source x) e = true).
Proof.
  intros V M Low C B I. split.
  - unfold forward_item. repeat match goal with
    | |- (match ?v with _ => _ end) = _ -> _ => destruct v eqn:?; try discriminate end.
    all: rewrite !andb_true_iff; intros [_ Base]; unfold forward_base in Base;
      destruct (slot _ _) in Base; [|discriminate]; rewrite !andb_true_iff in Base;
      cbn [remaining]; try rewrite andb_true_iff; try tauto.
    + split; [destruct t; reflexivity || discriminate|tauto].
    + split; [destruct w; reflexivity || discriminate|tauto].
  - unfold remaining. repeat match goal with
    | |- (match ?v with _ => _ end) = _ -> _ => destruct v; try discriminate end.
    + rewrite andb_true_iff. intros [Small S]. eapply read; [exact V|exact M|exact Low|exact C|exact B|exact I| |exact S].
      intros ->. discriminate.
    + rewrite andb_true_iff. intros [Small S]. eapply write; [exact V|exact M|exact Low|exact C|exact B|exact I| |exact S].
      intros ->. discriminate.
    + exact (pair md sy x V M Low C eb _ B _ _ _ I).
Qed.

Lemma quiet x e label : forward_item x e = true -> forallb no_local (reinst_lines (context x) label e) = true.
Proof.
  unfold forward_item. repeat match goal with
  | |- (match ?v with _ => _ end) = _ -> _ => destruct v eqn:?; try discriminate end.
  all: intros _; cbn [reinst_lines rpinst_lines access_place access_offset rraw_access]; rewrite forallb_app; apply andb_true_iff.
  1,2: split; [destruct (nm_find _ _); [reflexivity|rewrite forallb_app,SelectLoadItems.load; destruct (_ =? _); reflexivity]|].
  - unfold rraw_load,slot_store,with_slot. cbn zeta. destruct (nm_find _ _); [|destruct (slot _ _)];
      destruct t as [| | | |[]],k; discriminate || reflexivity.
  - destruct w,v; try discriminate; cbn [rraw_store EmitInst.width_value_class width_suffix];
      repeat match goal with
      | |- forallb _ (rload _ _ _ _ ++ _) = _ => rewrite forallb_app,SelectLoadItems.load
      | |- context [match nm_find ?n ?m with Some _ => _ | None => _ end] => destruct (nm_find n m)
      | |- context [match integer_immediate ?h ?n with Some _ => _ | None => _ end] => destruct (integer_immediate h n)
      end; reflexivity.
  - split.
    + unfold rflight_load. rewrite !forallb_app,SelectLoadItems.load.
      unfold rlower_load,lower_load,slot_load,with_slot. destruct (slot _ (KLower (KTmp n))), (off =? 0); reflexivity.
    + unfold rflight_store. rewrite !forallb_app, (proj2 (SelectPointerCopyItems.store _ _ _)).
      cbn [rstore_key]. destruct (nm_find _ _); [reflexivity|].
      now rewrite (proj2 (SelectPointerCopyItems.store _ _ _)).
Qed.

Definition residual x := match action x with
  | Instruction _ _ _ e => remaining (same_source x) e
  | _ => false end.

Lemma original x n eb pos e : action x = Instruction n eb pos e -> remaining (same_source x) e = true ->
  exists b, nth_error (fn_blocks (fn x)) n = Some b /\ original_at true b eb pos e = true.
Proof.
  intros Act Test. assert (Shape : source_count e = 1%nat /\ exists p, same_source x p = true).
  { unfold remaining in Test. repeat match type of Test with
    | (match ?v with _ => _ end) = _ => destruct v; try discriminate end.
    all: split; [reflexivity|]; try apply andb_true_iff in Test as [_ Test]; eauto. }
  destruct Shape as (One & p & S). unfold same_source in S. rewrite Act in S.
  destruct (nth_error _ _) as [b|]; [|discriminate]. exists b. split; [reflexivity|].
  unfold original_at. rewrite One. fold (forward_suffix b eb pos).
  destruct (forward_suffix _ _ _) as [|i xs]; [discriminate|].
  destruct (Validate.raw_access i) eqn:R; [|discriminate].
  destruct i; try reflexivity. destruct k; try reflexivity. destruct o; reflexivity || discriminate.
Qed.

(** Lowering already bounds the displacement. Even before encoding,
    the selector only needs the access shape and the source test. *)
Theorem enumerated md os x : valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> (fam_forward x = true <-> residual x = true).
Proof.
  intros V Built Member. unfold fam_forward,access_family,residual.
  destruct (action x) as [| |n eb pos e| |] eqn:Act; try reflexivity.
  assert (Item : forward_item x e = true <-> remaining (same_source x) e = true).
  { apply (SelectObligations.enumerated Built) in Member as
      (i & f & pl & rc & code & a & At & _ & Low & C & _ & _ & -> & Need).
    cbn [action] in Act. subst a.
    destruct Need as [Eq|[[_ Eq]|(j & block & Block & [[_ Eq]|[(k & op & Op & Eq)|Eq]])]]; try discriminate.
    injection Eq as <- <- <- <-.
    exact (reduced md _ (Item i f pl rc (Instruction n eb pos e)) eb e V (nth_error_In _ _ At) Low C
      (nth_error_In _ _ Block) (nth_error_In _ _ Op)). }
  rewrite andb_true_iff,Item. split; [tauto|]. intros R. split; [exact R|].
  destruct (original _ _ _ _ _ Act R) as (b & At & Orig). rewrite At,Orig,andb_true_l.
  unfold emitted. rewrite Act. apply quiet. now apply Item.
Qed.
