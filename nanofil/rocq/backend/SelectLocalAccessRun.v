(** The interpreter and the processor store a local variable at different
    addresses. We show that a [[check]] in the interpreter covers the
    bytes that the processor reads or writes in its stack [[frame]].
    For pointers we also account for the shadow word. *)
From Stdlib Require Import List Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Text Asm Plan Layout Regs Fuse EmitInst Emit Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64LoopGuard Amd64File Amd64AuditEffect Amd64Labels Amd64Compiled
  Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Amd64EmitListing Amd64LocalAccess
  Located LocatedAllocation LocatedTyped SelectRep SelectFile Gimso SelectFragment SelectCompare SelectAccessStep
  SelectStoreLine SelectDriver SelectSpill SelectLiteral SelectScalar SelectInv SelectMoves SelectLayout SelectCopy SelectWindows
  SelectLocalPrefix SelectLocalInit SelectLocalState SelectLocalWindow SelectLocalAccess SelectLocalForm
  SelectLocalPayload SelectLocalCheck SelectLocalBinding SelectLocalStore SelectAccessSource SelectLoadForm
  SelectLocalPair SelectLocalRead SelectLocalPointerStore
  SelectLoadLine SelectLoadResult SelectLoad SelectStoreForm SelectStore SelectLet SelectFootprint.
From Backend Require LocatedCuts SelectRuntime SelectForwardKeep.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope Z_scope.

Section CallerMode.
Context {allow_locals : bool}.

(** The compiler fuses the check and the access, skipping location
    records around them. Neither instruction allocates a local, so
    the same declarations remain pending after the pair. *)
Lemma access_pending x id off n r al ac q raw lead gap locs rest :
  access_ok x n r al ac = true -> local_raw_source q ac raw ->
  prepared_insts lead = [] -> prepared_insts gap = [] -> prepared_insts locs = [] ->
  declarations (lead ++ Let q A (CheckLocal id off n r al) [] :: gap ++ raw :: locs ++ rest) = declarations rest.
Proof.
  intros Test Shape Lead Gap Skip. rewrite (skip_declarations _ _ Lead).
  change (declarations (gap ++ raw :: locs ++ rest) = declarations rest).
  rewrite (skip_declarations _ _ Gap). transitivity (declarations (locs ++ rest)); [|now apply skip_declarations].
  destruct ac; try discriminate; cbn [local_raw_source] in Shape; now rewrite Shape.
Qed.

Lemma access_lines x n r al ac b i q raw :
  let tail := rlocal_raw_access (context x) b i ac in
  access_ok x n r al ac = true -> local_raw_source q ac raw -> tail <> [] /\
  exists z, operand_size z <= n /\
    ((exists d k t, raw = Let d k (RawLoad t 0) [Tmp q] /\ tail = rraw_load (context x) t k d /\
      scalar_load t k = Some z /\ In (d,k) (function_temps (fn x)) /\ kept x d = true /\
      has_location (context x) d = true) \/
    (exists width d k, raw = RawStore width 0 d (Tmp q) /\ tail = rraw_store (context x) width d /\
      r = Write /\ scalar_store_size width = Some z /\ Semantics.width_value_class width = Some k /\
      store_value x d k = true) \/
    (z = S64 /\ n = 8 /\ al = 8 /\ rc_framed (context x) = true /\
      ((exists d, raw = Let d P (RawLoadPointer 0 [AuxRead;AddressRead]) [Tmp q] /\ r = Read /\
        tail = flat_map local_load_eff_lines [AuxRead;AddressRead] ++ rflight_store (context x) d /\ pointer_home x d = true) \/
       (exists src, raw = RawStorePointer 0 src (Tmp q) [LowerWrite;AddressWrite] /\ r = Write /\
        tail = flat_map (local_store_eff_lines (context x) src) [LowerWrite;AddressWrite] /\
        match src with Tmp d => pointer_home x d = true | Const 0 => True | _ => False end)))).
Proof.
  destruct ac as [d k t [] []|width [] d []|d [] es p|[] src p es| |]; try discriminate.
  - intros tail. cbn [access_ok scalar_ok]. destruct (scalar_load t k) as [z|] eqn:Width; [|discriminate].
    rewrite !andb_true_iff,Z.leb_le. intros [[[Size Member] Kept] Home] ->. split.
    + destruct (load_decode (context x) d t k z _ Width eq_refl) as (line & op & Eq & _).
      unfold tail. cbn [rlocal_raw_access rraw_access]. congruence.
    + exists z. split; [exact Size|]. left. exists d,k,t. apply temp_member in Member. now auto 8.
  - intros tail. destruct r; try discriminate. cbn [access_ok scalar_ok].
    destruct (scalar_store_size width) as [z|] eqn:Width; [|discriminate].
    destruct (Semantics.width_value_class width) as [k|] eqn:Class; [|discriminate].
    rewrite andb_true_iff,Z.leb_le. intros [Size Home] ->. split; [exact (store_nonempty _ _ _ _ Width)|].
    exists z. split; [exact Size|]. right. left. exists width,d,k. now auto 8.
  - destruct es as [|[] es]; try discriminate. destruct es as [|[] es]; try discriminate.
    destruct es,p,r; try discriminate.
    intros tail. cbn [access_ok]. rewrite !andb_true_iff,!Z.eqb_eq. intros [[[-> ->] Frame] Home] ->.
    split; [discriminate|]. exists S64. split; [reflexivity|]. right. right. repeat split; try assumption.
    left. exists d. now auto.
  - destruct p; try discriminate. destruct es as [|[] es]; try discriminate. destruct es as [|[] es]; try discriminate.
    destruct es,r; try discriminate.
    intros tail. cbn [access_ok]. rewrite !andb_true_iff,!Z.eqb_eq. intros [[[-> ->] Frame] Home] ->.
    split.
    + cbn [tail rlocal_raw_access flat_map local_store_eff_lines]. intro E.
      apply app_eq_nil in E as [E _]. apply app_eq_nil in E as [_ E]. discriminate.
    + exists S64. split; [reflexivity|]. right. right. repeat split; try assumption.
      right. exists src. repeat split. destruct src as [|[]|]; try discriminate; auto.
Qed.

Theorem run_local_access_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge (mode : routing a) :
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving_by w md os a ge allow_locals mode (result:=result) fam_local_access.
Proof.
  intros Built Labels Typed Origins x c l pc u Ok Site Cut Machine Inv.
  destruct (local_site _ _ _ Built Ok) as (ord & eb & k & idx & id & off & n & r & al & ac & obj & size & Act & Scalar & Empty & Original & Member & Found & Params & Pass & Limit & Fits).
  destruct (instruction_window _ _ _ _ _ _ _ _ _ _ _ _ _ _ Built Act Empty Site Inv)
    as (s & st & locals & cs & b & pre & g & post & extra & rest & m & fuel & -> & -> & (_ & _ & Neg & _) & Active & B & Aligned & Prefix & Pick & One & Extra & Body & Here & Inside & Boundary & Next).
  change (fuel < 0) in Neg.
  destruct (original_interval false _ _ _ _ _ _ _ _ Aligned Prefix Pick (Original _ B)) as [Chunk All].
  destruct (local_interval _ _ _ _ _ _ _ _ _ Scalar All Chunk) as (q & raw & lead & gap & trail & Code & Shape & Lead & Gap & Trail).
  set (locs := trail ++ extra). assert (Skip : prepared_insts locs = []) by (unfold prepared_insts,locs in *; now rewrite flat_map_app,Trail,Extra).
  set (ins := lead ++ Let q A (CheckLocal id off n r al) [] :: gap ++ raw :: locs ++ rest).
  assert (Source : source g ++ extra ++ rest = ins) by (unfold ins,locs; rewrite Code,<- !app_assoc; cbn [app]; now rewrite <- !app_assoc).
  rewrite Source in Active,Body,Inv |- *.
  destruct (item_facts _ _ (proj1 Site)) as (At & _ & Plan & Ctx & _). apply nth_error_In in At. apply nth_error_In in B.
  pose proof Inv as [Ready Outside Origin Path Replay Back _ Roots Program Live].
  pose proof Program as (Valid & Plain & Reads & Env).
  destruct (declared w md c (fn x) _ _ st locals cs b (flat_map source pre) lead _ m fuel u q id off n r al size s
    Valid At Live Member B Body Lead Plan Ctx (here _ _ _ _ _ _ _ _ Active)) as (Layout & base & Lookup & Installed).
  assert (Has : local_objects (fn x) <> []) by (intro Bad; now rewrite Bad in Member).
  assert (Pending : declarations ins = declarations rest) by
    exact (access_pending x id off n r al ac q raw lead gap locs rest Scalar Shape Lead Gap Skip).
  assert (Q : In (q,A) (function_temps (fn x))).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [exact B|]. apply in_or_app. right.
    apply in_flat_map. exists (Let q A (CheckLocal id off n r al) []). split; [|now left].
    rewrite Body. apply in_or_app. right. unfold ins. apply in_or_app. right. now left. }
  set (lo := layout_of md). set (pm := lo_place lo (fn x)).
  assert (Pm : pm = allocated_placement (fn x) (lowered x) (context x)).
  { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
  pose proof (here _ _ _ _ _ _ _ _ Active) as Rep. pose proof (bounds_at _ _ _ _ _ _ _ _ Active) as Bounds.
  assert (Image : body pm (context x) s st u).
  { destruct Rep as (pl & rc & P & R & Image). cbn [at_inst lc_frame lf_fn lf_store] in P,R,Image.
    rewrite Plan in P. injection P as <-. rewrite Ctx in R. injection R as <-. exact Image. }
  pose proof Installed as (_ & _ & _ & Region & _ & o & root & Find & Size & Root & _).
  rewrite Found in Find. injection Find as <-.
  assert (Storage : storage (context x) id = Some (obj,root)) by (unfold storage; now rewrite Found,Root).
  destruct (access_lines x n r al ac (eb_label eb) (decimal idx) q raw Scalar Shape) as (Nonempty & z & Width & Cases).
  destruct (payload _ _ _ _ _ _ _ _ _ _ _ _ _ r _ _ c Installed Layout Found (area _ _ _ _ _ _ _ _ Active _ _ Plan Ctx)
    Bounds (proj1 (body_frame _ _ _ _ _ Image)) (reached_bytes _ _ _ _ _ Program Ready Path) Params ltac:(now rewrite <- Size) Width)
    as (Allowed & Addr & Access & Owned & Data).
  pose proof (proj1 (local_pass_spec _ _ _ _ Params) Pass) as Range.
  destruct Range as (Low & High & Align). rewrite Size in High.
  assert (Exact : raw_address (Values.addr base+off) 0 = Values.addr base+off).
  { destruct (proj1 Replay _ _ Region) as [Lo Hi]. cbn [r_end] in Hi. unfold raw_address. rewrite Z.add_0_r. apply Z.mod_small.
    destruct Params as (_ & Pos & _). lia. }
  destruct (checked_local ge md (fn x) _ _ st locals cs (b_label b) gap (raw::locs ++ rest) (b_jump b) m fuel q id off n r al base
    Valid At Pm Q Gap Lookup Allowed) as (last & Checked & Ghost & Word).
  set (curr := cursor (fn x) st locals cs (b_label b) ins (b_jump b) m fuel).
  set (before := cursor (fn x) last locals cs (b_label b) (raw::locs ++ rest) (b_jump b) m fuel).
  assert (Run : local_path ge lo [] curr before).
  { eapply rt_trans; [|exact Checked]. now apply local_locations. }
  set (lines := local_check (rc_cx (context x)) (eb_label eb) (decimal idx) id off (mkKind n (rights_write r) al)).
  set (tail := rlocal_raw_access (context x) (eb_label eb) (decimal idx) ac) in *.
  assert (Eq : emitted x = lines ++ tail) by (unfold emitted; now rewrite Act).
  rewrite Eq in Here,Inside,Boundary,Next. rewrite length_app,Nat.add_assoc in Inside,Boundary,Next.
  refine (check_segment_by a c lo curr mode ge _ _ (start os x) u _ _ _ _ obj off n r al tail Found Pass Limit _ Fits Labels Here _ _).
  - destruct Params as (_ & _ & H). lia.
  - intros i Range. fold lines in Range. apply Inside. destruct tail; [contradiction|cbn [length]; lia].
  - intros v Same Address Shadow Placed. fold lines in Placed |- *. rewrite Addr in Address.
    destruct Cases as [(d & cls & t & -> & Lines & Load & DI & DH & Dst)|[(width & d & cls & -> & Lines & -> & Store & Class & Home)|Pair]];
      try rewrite Lines in Placed,Inside,Boundary,Next.
    + assert (Inventory : pm_temps pm = function_temps (fn x)) by now rewrite Pm.
      rewrite <- Inventory in DI.
      assert (HD : integer_destination pm (context x) c s m u d).
      { apply (load_destination _ x _ _ _ _ _ _ Ctx Pm DH Dst). intros ofs Place.
        apply slot_accessible; [exact Bounds| |exact (proj1 (body_frame _ _ _ _ _ Image))].
        eapply (slots _ _ _ _ _ _ _ _ Active _ _ d cls ofs Plan Ctx); cbn [at_inst lc_frame lf_fn]; rewrite <- Pm; [exact DI|now left]. }
      refine (payload_segment_by md a mode ge _ _ c s (fn x) _ _ st last locals cs (b_label b) ins locs rest (b_jump b)
        m fuel u v (Values.addr base+off) (Obj base) n r al q (Values.addr base+off) 0 d t cls z _ Plan Ctx Load HD DI _ Rep (proj1 Same) (proj1 (proj2 Same))
        (fun s => preserve_body _ _ _ _ _ _ Same) _ Width Allowed Skip (local_run _ _ _ _ _ Run) Ghost Word Exact Placed _ _).
      * intros j J. change (In (d,j) (pm_temps pm)) in J. rewrite Inventory in DI,J.
        exact (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ Valid At) J DI).
      * unfold readable. rewrite Address. split; [left; intros; apply Owned|now split].
      * intros I. apply Inside. lia.
      * intros next final More [_ [out ->]] State Effect (Eff & results & Steps & Preserved & Flow).
        destruct Boundary as [Boundary Begin]. rewrite Boundary. apply local_leaf. split; [reflexivity|]. split; [now apply Next|].
        constructor; try assumption.
        -- destruct Path as (ticks & init & first & Negative & BeginPath & Reach). exists ticks,init,first.
           split; [exact Negative|]. split; [exact BeginPath|eapply SelectLiveness.append_core; eassumption].
        -- exact (replay_local _ _ _ _ _ _ _ Program Ready (replay_local _ _ _ _ _ _ _ Program Ready Replay Run) Steps).
        -- unfold backed. rewrite (proj1 (proj2 (proj2 (proj2 Effect)))). exact Back.
        -- apply running; [|exists s; eapply keep_frame; eassumption|exact Begin].
           split; [reflexivity|]. split; [intro Bad; now elim (Has Bad)|]. split; [exact Neg|discriminate].
        -- eapply private_roots; [exact Ready|exact Active|exact State|exact Roots|exact Effect|reflexivity|discriminate|discriminate|exact Origins|exact Program|exact Path|exact Live|exact (proj2 (proj2 Preserved))| |].
           { intros K ro pl rc f Lower Ctx0 Meta BP Before.
             destruct (SelectForwardKeep.follow_body _ _ _ _ _ _ K ro u Valid Plain Reads Env Ready Path Run Before) as [_ [Prior _]].
             rewrite BP in Prior. eapply SelectMapFlow.flow_row with (l:=before) (md:=md) (pl:=pl); [exact Lower|exact Ctx0|exact Flow|exact Meta|exact Prior]. }
           intros K ro Meta Old.
           destruct (SelectForwardKeep.follow_body _ _ _ _ _ _ K ro u Valid Plain Reads Env Ready Path Run Old) as [Reached Current].
           eapply local_demands; [exact Valid|exact Plain|exact Reads|exact Env|exact Ready|exact Reached|exact Steps|exact Flow|
             eapply ghost_rep; [exact Ghost|exact Rep]|exact State|exact Meta|exact (proj1 Eff)|exact Current].
        -- eapply keep_locals; [exact Active|exact State|exact Live|discriminate|discriminate|exact Effect|].
           split; [reflexivity|]. split; [exact (eq_sym Pending)|exact (proj2 (proj2 Preserved))].
    + refine (store_local_by w md os a mode ge c s (fn x) _ _ st last locals cs (b_label b) ins locs rest (b_jump b) m fuel u v q id size base obj root off d width cls z _ n al
        Plan Ctx Origins At Pm Store Class _ Image Same Address Access _ Width Allowed Skip Run Ghost _ Word Exact Pending Member Lookup Layout Storage Installed Low High Neg Active
        (ex_intro (fun pc => inv_by w md os a ge allow_locals mode c curr pc u) (start os x) Inv) Placed _ Boundary _).
      * apply (store_home x pm c s u cls d Pm Bounds Home). intros name src ofs Temp Place.
        eapply (slots _ _ _ _ _ _ _ _ Active _ _ name src ofs Plan Ctx); cbn [at_inst lc_frame lf_fn]; rewrite <- Pm; [exact Temp|now left].
      * left. intros; apply Owned.
      * apply (Typed c _ Ready). destruct Path as (ticks & init & first & Negative & StartPath & Reach).
        exists ticks,init,first. split; [exact Negative|]. split; [exact StartPath|].
        eapply SelectLiveness.append_core; [exact Reach|exact (local_run _ _ _ _ _ Run)].
      * intros i I. apply Inside. lia.
      * intros. now apply Next.
    + destruct Pair as (-> & -> & -> & Framed & Pair).
      assert (Test : local_pass off size 8 8 = true) by now rewrite <- Size.
      destruct (pair_slots _ _ _ _ _ _ _ _ _ _ Layout Storage (area _ _ _ _ _ _ _ _ Active _ _ Plan Ctx) Params Test) as [_ Slot].
      destruct (shadow_access _ _ _ m _ _ _ Bounds Slot (proj1 (body_frame _ _ _ _ _ Image))) as (Target & Aux & Priv).
      rewrite Target in Shadow.
      destruct Pair as [(d & -> & -> & Lines & Home)|(src & -> & -> & Lines & Home)]; rewrite Lines in Nonempty,Placed,Inside,Boundary,Next.
      * refine (read_local_by w md os a mode ge c s x st last locals cs (b_label b) lead gap locs rest (b_jump b) m fuel u v q id size base obj root off d _
          Plan Ctx Origins At Pm Home Image Same Address Shadow Access Aux (fun t => Owned t Read) (Priv v Read) Data Allowed Lead Gap Skip Run Ghost Word Exact
          Q Pending Member Lookup Layout Storage Framed Test Params Neg Active
          (ex_intro (fun pc => inv_by w md os a ge allow_locals mode c curr pc u) (start os x) Inv) Placed _ Boundary _).
        -- intros i I. apply Inside. lia.
        -- intros. now apply Next.
      * refine (write_local_by w md os a mode ge c s x st last locals cs (b_label b) ins locs rest (b_jump b) m fuel u v q id size base obj root off src _
          Plan Ctx Origins At Pm Home Image Same Slot Address Shadow Access Aux (fun t => Owned t Write) (fun t => Priv t Write) Allowed Skip Run Ghost _ Word Exact
          Pending Member Lookup Layout Storage Installed Low High Align Neg Active
          (ex_intro (fun pc => inv_by w md os a ge allow_locals mode c curr pc u) (start os x) Inv) Nonempty Placed _ Boundary _).
        -- apply (Typed c _ Ready). destruct Path as (ticks & init & first & Negative & StartPath & Reach).
           exists ticks,init,first. split; [exact Negative|]. split; [exact StartPath|].
           eapply SelectLiveness.append_core; [exact Reach|exact (local_run _ _ _ _ _ Run)].
        -- intros i I. apply Inside. lia.
        -- intros. now apply Next.
Qed.
Definition run_local_access {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge hs :=
  @run_local_access_by result OutsideStep w md os rt a ge (FileRun a hs).
End CallerMode.
