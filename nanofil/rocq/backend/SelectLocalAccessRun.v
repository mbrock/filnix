(** A local [[check]] and its scalar access use different addresses
    in the two machines. We match the reserved IR bytes to the payload
    in the active [[frame]] before running the load or store. *)
From Stdlib Require Import List Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Text Asm Plan Layout Regs Fuse EmitInst Emit Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64LoopGuard Amd64File Amd64AuditEffect Amd64Labels Amd64Compiled
  Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Amd64EmitListing Amd64LocalAccess
  Located LocatedAllocation LocatedTyped SelectRep SelectFile Gimso SelectFragment SelectCompare SelectAccessStep
  SelectStoreLine SelectDriver SelectSpill SelectLiteral SelectScalar SelectInv SelectMoves SelectLayout SelectCopy SelectWindows
  SelectLocalPrefix SelectLocalInit SelectLocalState SelectLocalWindow SelectLocalAccess SelectLocalForm
  SelectLocalPayload SelectLocalCheck SelectLocalBinding SelectLocalStore SelectAccessSource SelectLoadForm
  SelectLoadLine SelectLoadResult SelectLoad SelectStoreForm SelectStore SelectLet SelectFootprint.
From Backend Require LocatedCuts SelectRuntime SelectForwardKeep.
Import ListNotations.
Local Open Scope Z_scope.

Lemma scalar_lines x n r ac b i q raw :
  let tail := rlocal_raw_access (context x) b i ac in
  scalar_ok x n r ac = true -> scalar_source q ac raw -> tail <> [] /\
  exists z, operand_size z <= n /\
    ((exists d k t, raw = Let d k (RawLoad t 0) [Tmp q] /\ tail = rraw_load (context x) t k d /\
      scalar_load t k = Some z /\ In (d,k) (function_temps (fn x)) /\ kept x d = true /\
      has_location (context x) d = true) \/
    (exists width d k, raw = RawStore width 0 d (Tmp q) /\ tail = rraw_store (context x) width d /\
      r = Write /\ scalar_store_size width = Some z /\ Semantics.width_value_class width = Some k /\
      store_value x d k = true)).
Proof.
  destruct ac as [d k t [] []|width [] d []| | | |]; try discriminate.
  - intros tail. cbn [scalar_ok]. destruct (scalar_load t k) as [z|] eqn:Width; [|discriminate].
    rewrite !andb_true_iff,Z.leb_le. intros [[[Size Member] Kept] Home] ->. split.
    + destruct (load_decode (context x) d t k z _ Width eq_refl) as (line & op & Eq & _).
      unfold tail. cbn [rlocal_raw_access rraw_access]. congruence.
    + exists z. split; [exact Size|]. left. exists d,k,t. apply temp_member in Member. now auto 8.
  - intros tail. destruct r; try discriminate. cbn [scalar_ok].
    destruct (scalar_store_size width) as [z|] eqn:Width; [|discriminate].
    destruct (Semantics.width_value_class width) as [k|] eqn:Class; [|discriminate].
    rewrite andb_true_iff,Z.leb_le. intros [Size Home] ->. split; [exact (store_nonempty _ _ _ _ Width)|].
    exists z. split; [exact Size|]. right. exists width,d,k. now auto 8.
Qed.

Theorem run_local_access {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge hs :
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_family w md os a ge hs (result:=result) fam_local_access.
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
  destruct (declared w md c (fn x) _ _ st locals cs b (flat_map source pre) lead _ m fuel u q id off n r al size
    Live Member B Body Lead Plan Ctx) as (-> & Fn & Layout & base & Lookup & Installed).
  pose proof (continuation _ _ _ _ _ _ _ _ Active) as Top. change (s = call_machine c) in Top. subst s.
  assert (Has : local_objects (fn x) <> []) by (intro Bad; now rewrite Bad in Member).
  assert (Start : declarations ins = []).
  { unfold ins in Body |- *. rewrite (skip_declarations _ _ Lead). rewrite app_assoc in Body.
    exact (past_prefix _ _ _ _ _ (proj1 (proj2 (proj2 (Live Has)))) B Body ltac:(intros; reflexivity)). }
  assert (End : declarations rest = []).
  { unfold ins,declarations in Start. rewrite flat_map_app in Start. apply app_eq_nil in Start as [_ Start].
    cbn [flat_map app] in Start. rewrite flat_map_app in Start. apply app_eq_nil in Start as [_ Start].
    cbn [flat_map] in Start. apply app_eq_nil in Start as [_ Start]. rewrite flat_map_app in Start. now apply app_eq_nil in Start. }
  assert (Q : In (q,A) (function_temps (fn x))).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [exact B|]. apply in_or_app. right.
    apply in_flat_map. exists (Let q A (CheckLocal id off n r al) []). split; [|now left].
    rewrite Body. apply in_or_app. right. unfold ins. apply in_or_app. right. now left. }
  set (lo := layout_of md). set (pm := lo_place lo (fn x)).
  assert (Pm : pm = allocated_placement (fn x) (lowered x) (context x)).
  { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
  pose proof (here _ _ _ _ _ _ _ _ Active) as Rep. pose proof (bounds_at _ _ _ _ _ _ _ _ Active) as Bounds.
  assert (Image : body pm (context x) (call_machine c) st u).
  { destruct Rep as (pl & rc & P & R & Image). cbn [at_inst lc_frame lf_fn lf_store] in P,R,Image.
    rewrite Plan in P. injection P as <-. rewrite Ctx in R. injection R as <-. exact Image. }
  pose proof Installed as (_ & _ & _ & Region & _ & o & root & Find & Size & Root & _).
  rewrite Found in Find. injection Find as <-.
  assert (Storage : storage (context x) id = Some (obj,root)) by (unfold storage; now rewrite Found,Root).
  destruct (scalar_lines x n r ac (eb_label eb) (decimal idx) q raw Scalar Shape) as (Nonempty & z & Width & Cases).
  destruct (payload _ _ _ _ _ _ _ _ _ _ _ _ _ r _ _ c Installed Layout Found (area _ _ _ _ _ _ _ _ Active _ _ Plan Ctx)
    Bounds (proj1 (body_frame _ _ _ _ _ Image)) (reached_bytes _ _ _ _ _ Program Ready Path) Params ltac:(now rewrite <- Size) Width)
    as (Allowed & Addr & Access & Owned & Data).
  pose proof (proj1 (local_pass_spec _ _ _ _ Params) Pass) as Range.
  destruct Range as (Low & High & _). rewrite Size in High.
  assert (Exact : raw_address (base+off) 0 = base+off).
  { destruct (proj1 Replay _ _ Region) as [Lo Hi]. cbn [r_end] in Hi. unfold raw_address. rewrite Z.add_0_r. apply Z.mod_small.
    destruct Params as (_ & Pos & _). lia. }
  destruct (checked_local ge md (fn x) _ _ st locals [] (b_label b) gap (raw::locs ++ rest) (b_jump b) m fuel q id off n r al base
    Valid At Pm Q Gap Lookup Allowed) as (last & Checked & Ghost & Word).
  set (curr := cursor (fn x) st locals [] (b_label b) ins (b_jump b) m fuel).
  set (before := cursor (fn x) last locals [] (b_label b) (raw::locs ++ rest) (b_jump b) m fuel).
  assert (Run : local_path ge lo [] curr before).
  { eapply rt_trans; [|exact Checked]. now apply local_locations. }
  set (lines := local_check (rc_cx (context x)) (eb_label eb) (decimal idx) id off (mkKind n (rights_write r) al)).
  set (tail := rlocal_raw_access (context x) (eb_label eb) (decimal idx) ac) in *.
  assert (Eq : emitted x = lines ++ tail) by (unfold emitted; now rewrite Act).
  rewrite Eq in Here,Inside,Boundary,Next. rewrite length_app,Nat.add_assoc in Inside,Boundary,Next.
  refine (check_segment a c lo curr hs ge _ _ (start os x) u _ _ _ _ obj off n r al tail Found Pass Limit _ Fits Labels Here _ _).
  - destruct Params as (_ & _ & H). lia.
  - intros i Range. fold lines in Range. apply Inside. destruct tail; [contradiction|cbn [length]; lia].
  - intros v Same Address Placed. fold lines in Placed |- *. rewrite Addr in Address.
    destruct Cases as [(d & cls & t & -> & Lines & Load & DI & DH & Dst)|(width & d & cls & -> & Lines & -> & Store & Class & Home)];
      rewrite Lines in Placed,Inside,Boundary,Next.
    + assert (Inventory : pm_temps pm = function_temps (fn x)) by now rewrite Pm.
      rewrite <- Inventory in DI.
      assert (HD : integer_destination pm (context x) c (call_machine c) m u d).
      { apply (load_destination _ x _ _ _ _ _ _ Ctx Pm DH Dst). intros ofs Place.
        apply slot_accessible; [exact Bounds| |exact (proj1 (body_frame _ _ _ _ _ Image))].
        eapply (slots _ _ _ _ _ _ _ _ Active _ _ d cls ofs Plan Ctx); cbn [at_inst lc_frame lf_fn]; rewrite <- Pm; [exact DI|now left]. }
      refine (payload_segment md a hs ge _ _ c (call_machine c) (fn x) _ _ st last locals [] (b_label b) ins locs rest (b_jump b)
        m fuel u v (base+off) (Obj base) n r al q (base+off) 0 d t cls z _ Plan Ctx Load HD DI _ Rep (proj1 Same) (proj1 (proj2 Same))
        (fun s => preserve_body _ _ _ _ _ _ Same) _ Width Allowed Skip (local_run _ _ _ _ _ Run) Ghost Word Exact Placed _ _).
      * intros j J. change (In (d,j) (pm_temps pm)) in J. rewrite Inventory in DI,J.
        exact (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ Valid At) J DI).
      * unfold readable. rewrite Address. split; [left; intros; apply Owned|now split].
      * intros I. apply Inside. lia.
      * intros next final More [_ [out ->]] State Effect (Eff & results & Steps & Preserved & Flow).
        destruct Boundary as [Boundary Begin]. rewrite Boundary. apply leaf. split; [now apply Next|].
        constructor; try assumption.
        -- destruct Path as (ticks & init & first & Negative & BeginPath & Reach). exists ticks,init,first.
           split; [exact Negative|]. split; [exact BeginPath|eapply SelectLiveness.append_core; eassumption].
        -- exact (replay_local _ _ _ _ _ _ _ Program Ready (replay_local _ _ _ _ _ _ _ Program Ready Replay Run) Steps).
        -- unfold backed. rewrite (proj1 (proj2 (proj2 (proj2 Effect)))). exact Back.
        -- apply running; [|exists (call_machine c); eapply keep_frame; eassumption|exact Begin].
           split; [reflexivity|]. split; [intro Bad; now elim (Has Bad)|]. split; [exact Neg|discriminate].
        -- eapply private_roots; [exact Ready|exact Active|exact State|exact Roots|exact Effect|reflexivity|discriminate|discriminate|exact Origins|exact Program|exact Path|exact Live|exact (proj2 (proj2 Preserved))| |].
           { intros K ro pl rc f Lower Ctx0 Meta BP Before.
             destruct (SelectForwardKeep.follow_body _ _ _ _ _ _ K ro u Valid Plain Reads Env Ready Path Run Before) as [_ [Prior _]].
             rewrite BP in Prior. eapply SelectMapFlow.flow_row with (l:=before) (md:=md) (pl:=pl); [exact Lower|exact Ctx0|exact Flow|exact Meta|exact Prior]. }
           intros K ro Meta Old.
           destruct (SelectForwardKeep.follow_body _ _ _ _ _ _ K ro u Valid Plain Reads Env Ready Path Run Old) as [Reached Current].
           eapply local_demands; [exact Valid|exact Plain|exact Reads|exact Env|exact Ready|exact Reached|exact Steps|exact Flow|
             eapply ghost_rep; [exact Ghost|exact Rep]|exact State|exact Meta|exact (proj1 Eff)|exact Current].
        -- eapply keep_locals; [exact Active|exact Live|discriminate|discriminate|exact Effect|].
           split; [reflexivity|]. split; [change (declarations rest = declarations ins); congruence|exact (proj2 (proj2 Preserved))].
    + refine (store_local w md os a hs ge c (fn x) _ _ st last locals (b_label b) ins locs rest (b_jump b) m fuel u v q id size base obj root off d width cls z _ n al
        Plan Ctx Origins At Pm Store Class _ Image Same Address Access _ Width Allowed Skip Run Ghost _ Word Exact Fn Start End Member Lookup Layout Storage Installed Low High Neg Active
        (ex_intro (fun pc => inv w md os a ge c curr pc u) (start os x) Inv) Placed _ Boundary _).
      * apply (store_home x pm c (call_machine c) u cls d Pm Bounds Home). intros name src ofs Temp Place.
        eapply (slots _ _ _ _ _ _ _ _ Active _ _ name src ofs Plan Ctx); cbn [at_inst lc_frame lf_fn]; rewrite <- Pm; [exact Temp|now left].
      * left. intros; apply Owned.
      * apply (Typed c _ Ready). destruct Path as (ticks & init & first & Negative & StartPath & Reach).
        exists ticks,init,first. split; [exact Negative|]. split; [exact StartPath|].
        eapply SelectLiveness.append_core; [exact Reach|exact (local_run _ _ _ _ _ Run)].
      * intros i I. apply Inside. lia.
      * intros. now apply Next.
Qed.
