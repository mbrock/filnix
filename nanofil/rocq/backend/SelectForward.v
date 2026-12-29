(** A load or store may rely on a [[check]] several instructions back.
    We use the IR permission at the access itself and compare its
    pointer with the address that the processor computes. *)

From Stdlib Require Import List ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Validate Dominance.
From Nanofil Require Doomed.
From Backend Require Import Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64File Amd64Checks Amd64AllocatedHome Amd64RawLoad Amd64RawStore Located LocatedAllocation LocatedTyped
  SelectRep SelectFile Gimso EmitInst SelectRetained SelectScalar SelectFragment Emit
  Amd64Compiled Amd64StaticUsesLines Amd64Labels Amd64EmitListing SelectLayout SelectDriver
  Amd64AuditCompiler Amd64AuditEffect Amd64Survives SelectMoves SelectLoadForm
  SelectWindows SelectAccessSetup SelectAccessRun SelectAccessPath SelectAccessSource
  SelectLoad SelectLoadResult SelectLoadLine SelectStoreForm SelectStoreLine SelectStoreResult SelectStoreRetained SelectStore
  SelectLet SelectCompare SelectFootprint SelectInv SelectForwardUse SelectForwardAddress SelectForwardForm SelectForwardSite.
From Backend Require LocatedCuts LocatedForward SelectPollPath.
Import ListNotations.
Local Open Scope Z_scope.

Section File.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (hs : nat -> nat -> havoc).
Let lo := layout_of md.

Theorem forward_run :
  validated md -> force_pieces (module_code_allocated md) = Some os ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands lo l) ->
  run_family w md os a ge hs fam_forward.
Proof.
  intros Valid Built Typed x c l pc u Ok Site Cut _ Inv.
  destruct (access_site true forward_item os md x Ok) as (ord & eb & off & e & Act & Test & Empty & Original).
  destruct Site as (X & Fn & Listing & Match). unfold matches in Match. rewrite Act in Match.
  assert (Here : pc = start os x /\ instruction_at x ord eb off e (lf_at (lc_frame l))).
  { destruct (lf_at _) as [|name [pred|]|]; try contradiction. destruct Match as [Here|[R _]]; [exact Here|].
    rewrite Empty in R. contradiction. }
  clear Match. destruct Here as [Start Site].
  pose proof Inv as [Ready Outside Origin Path Replay Map Phase Roots Program].
  destruct Phase as [inner fr st cs fuel pc u Frame _ _ _ _|l pc u Control [entry Active] _|l pc u r z Resume _ _].
  { destruct Site as (b & pre & g & post & _ & _ & _ & _ & _ & Point & _).
    unfold call_frame in Frame. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks (call_function inner)); [discriminate|].
    injection Frame as <-. cbn [lc_frame placed lf_at fr_at] in Point. destruct (variadic_func _); discriminate. }
  2: { subst pc. destruct Resume as (y & Y & R & Bound). pose proof (resume_bound os md _ _ R).
    destruct (file_apart os md x y Built X Y) as [->|[A|A]]; unfold finish in *; lia. }
  subst pc. destruct l as [[f st locals doom pt] cs m fuel].
  destruct Control as (Doom & Objects & Neg & _).
  cbn [lc_frame lc_callers lf_fn lf_at lf_locals lf_doomed] in Fn,Doom,Objects,Site. subst f doom.
  pose proof (here _ _ _ _ _ _ _ _ Active) as Rep. pose proof (bounds_at _ _ _ _ _ _ _ _ Active) as Bounds.
  pose proof (instruction_position os _ _ _ _ _ _ Act Site) as Pos.
  pose proof (position_lines _ _ _ _ _ Listing _ _ _ Pos) as Placed.
  destruct Site as (b & pre & g & post & B & E & Aligned & Prefix & Pick & Point & _).
  destruct (original_interval true _ _ _ _ _ _ _ _ Aligned Prefix Pick (Original _ B)) as [Chunk _].
  destruct (forward_shape _ _ _ Test Chunk) as (p & delta & lead & raw & trail & q & kind & need & tail &
    Code & Lead & Trail & Only & Raw & Base & Transfer & Lines).
  unfold forward_base in Base. cbn zeta in Base.
  destruct (nm_find p _) as [src|] eqn:Reg; [|discriminate].
  destruct (slot _ _) as [slotP|] eqn:Slot; [|discriminate].
  rewrite !andb_true_iff in Base. destruct Base as [[[Fits PI] PH] Same]. apply temp_member in PI.
  destruct (same_source_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Act B Aligned Prefix Only Raw Same) as [Source Use].
  assert (Next : aligned (lowered x) b eb ((pre ++ [g]) ++ post)) by (now rewrite <- app_assoc).
  destruct (suffix_site os md x X Listing ord b eb (pre ++ [g]) post B E Next)
    as ([Cut' Begin] & extra & rest & Tail & Extra & Site').
  rewrite <- app_assoc in Tail. cbn [app] in Tail. rewrite Code,Tail,<- app_assoc in Point,Use.
  set (ins := raw :: (trail ++ extra) ++ rest).
  assert (Pt : pt = Exec (b_label b) (lead ++ ins) (b_jump b)) by (rewrite Point; cbn [app]; now rewrite (app_assoc trail extra rest)).
  clear Point. subst pt. cbn [app] in Use. rewrite (app_assoc trail extra rest) in Use.
  assert (End : (start os x + List.length (emitted x))%nat =
    (S (List.length (before_block os (index x) (fn x) (lowered x) (context x) ord)) +
     List.length (flat_map (reinst_lines (context x) (eb_label eb)) (flat_map chosen (pre ++ [g]))))%nat).
  { unfold start,emitted. rewrite Act,flat_map_app,Prefix,flat_map_app,length_app.
    cbn [flat_map]. rewrite Pick,app_nil_r. cbn [flat_map]. rewrite app_nil_r. lia. }
  assert (Interior : forall j, (start os x < j < start os x + List.length (emitted x))%nat -> cuts os md j = false).
  { intros j Range. apply (window_interior os md x (start os x) j Built X (Nat.le_refl _)).
    unfold window. rewrite Empty,Nat.sub_diag. exact Range. }
  unfold emitted in Placed,Interior,End. rewrite Act in Placed,Interior,End. rewrite (Lines _ _ eq_refl) in Placed,Interior,End.
  destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At.
  pose proof (valid_function_temps _ _ Valid At) as Unique.
  set (pm := lo_place lo (fn x)).
  assert (Pm : pm = allocated_placement (fn x) (lowered x) (context x)).
  { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
  assert (Inventory : pm_temps pm = function_temps (fn x)) by now rewrite Pm.
  assert (Home : pm_home pm p = HReg src /\ pm_lower pm p = HSlot slotP).
  { rewrite Pm. cbn [allocated_placement pm_home pm_lower]. unfold temp_home,lower_home,key_pm_loc.
    unfold kept in PH. now rewrite PH,Reg,Slot. }
  destruct Home as [HP LP].
  assert (Body : body pm (context x) entry st u).
  { pose proof Rep as (pl & rc & Plan' & Ctx' & Body).
    cbn [lc_frame lf_fn lf_store] in Plan',Ctx',Body. rewrite Plan in Plan'. injection Plan' as <-.
    rewrite Ctx in Ctx'. injection Ctx' as <-. exact Body. }
  assert (Last : prepared_insts (trail ++ extra) = []) by (unfold prepared_insts in *; now rewrite flat_map_app,Trail,Extra).
  set (cur := cursor (fn x) st locals cs (b_label b) ins (b_jump b) m fuel).
  pose proof Roots as (K & ro & arrays & Ret & Old & Parents & Free). pose proof Program as (_ & Plain & Reads & Env).
  pose proof (local_locations ge lo [] (fn x) st locals cs (b_label b) lead ins (b_jump b) m fuel Lead) as Strip.
  destruct (SelectForwardKeep.follow_body _ _ _ _ _ _ K ro u Valid Plain Reads Env Ready Path Strip Old) as [Reach Current].
  destruct (reached_ready _ _ _ _ cur Valid Plain Reads Env Ready Reach) as [_ [D Defined]].
  pose proof (replay_local _ _ _ _ _ _ _ Program Ready Replay Strip) as History.
  pose proof (LocatedForward.current_forward w md ge c cur Valid Plain Reads Env (fun _ _ _ => History)) as Forward.
  destruct (Forward (b_label b) raw _ (b_jump b) q kind delta need p Ready Reach eq_refl eq_refl Raw Source)
    as ([addr cap] & Q & Input & Pass).
  assert (OriginAt : get_reg S64 (home_register src) u = addr /\ exists lw, lower_on K m ro u lw cap).
  { destruct Use as [Use|Held].
    - assert (Live : LocatedNeed.needed (fn x) (Exec (b_label b) ins (b_jump b)) p).
      { eapply block_use; [exact Defined|].
        assert (Skip : filter unlocated lead = []) by (apply length_zero_iff_nil; now rewrite source_length,Lead).
        rewrite filter_app,Skip in Use. exact Use. }
      destruct (forward_home w md K m ro u (lc_frame cur) p (mkPtr addr cap) slotP src (context x) entry
        (proj1 Current) Body PI (fun k J => LocatedCuts.unique_class _ _ _ _ Unique J PI) Live (Input Live) HP LP) as [Address Root].
      split; [exact Address|eexists; exact Root].
    - assert (Win : SelectForwardWindow.forward_window md (lc_frame cur) p q (mkPtr addr cap)).
      { refine (held_at md x b eb off pre g post lead raw ((trail ++ extra) ++ rest) st locals None p q _ src slotP D
          kind delta need Valid At (nth_error_In _ _ B) Pm Aligned Prefix _ Lead Defined Raw _ PI HP LP Q Held).
        + rewrite Code,Tail,<- app_assoc. cbn [app]. now rewrite (app_assoc trail extra rest).
        + destruct Transfer; exact I. }
      destruct Current as (_ & Retain & HeldHome). split.
      + pose proof (HeldHome p q _ Win) as Cell. change (st (pm_home pm p) = CWord (WInt addr)) in Cell. rewrite HP in Cell.
        rewrite <- Inventory in PI. destruct (body_homes _ _ _ _ _ Body p P (HReg src) PI (or_introl (eq_sym HP))) as [_ Bits].
        rewrite Cell in Bits. exact Bits.
      + destruct (Retain p q _ Win) as (lw & Kept & Native). exists lw. left. left. split; [exact Native|now right]. }
  destruct OriginAt as [Address [lw Root]]. cbn [ptr_addr ptr_cap lc_mem cursor] in Pass.
  assert (H : retained_on w md c cur u K ro arrays) by (destruct Ret; constructor; assumption).
  pose proof (retained_heap _ _ _ _ _ _ _ _ H) as Heap.
  assert (Nonempty : tail <> []).
  { clear -Transfer. destruct Transfer as [d k t z r Width Dst _ _|t v z k Width Class Frame Data].
    - destruct (load_decode _ _ _ _ _ _ Width Dst) as (line & op & -> & _). discriminate.
    - destruct v as [d|num|]; [| |discriminate].
      + cbn [store_value] in Data. apply andb_true_iff in Data as [_ Reg].
        destruct (nm_find _ _) as [r|] eqn:R; [|discriminate].
        destruct (store_decode _ _ _ _ _ Width R) as (line & -> & _). discriminate.
      + destruct t; try discriminate; cbn [rraw_store EmitInst.width_value_class EmitOps.width_suffix]; try discriminate.
        destruct (integer_immediate false num); [discriminate|]. intro Bad. apply app_eq_nil in Bad as [_ Bad]. discriminate. }
  cbn [List.length] in Interior,End. rewrite Nat.add_succ_r,<- Nat.add_succ_l in End.
  refine (forward_move a hs ge lo (cuts os md) (rep os md (inv w md os a ge)) c _ cur u (start os x)
    src delta tail Fits Placed (local_run _ _ _ _ _ Strip) _ _).
  { apply Interior. destruct tail; [contradiction|cbn [List.length]; lia]. }
  set (v := set_reg S64 RAX (raw_address (get_reg S64 (home_register src) u) delta) u).
  intros Payload Exact. rewrite Address in Exact. rewrite <- Exact in Pass.
  assert (State : active md entry cur u) by (exists (lowered x),(context x); auto).
  assert (Ghost : SelectAccessStep.only_ghosts st st) by (split; [intros h a' Cell _; now exists h|now split]).
  clear Lines. destruct Transfer as [d k t z r Width Dst DI DH|t d z k Width Class Frame Data].
  - assert (Size : access_size_align (XLoad t) = (operand_size z,1)).
    { destruct t as [| | | |[]], k; try discriminate; injection Width as <-; reflexivity. }
    rewrite Size in Pass. cbn [fst snd] in Pass. apply temp_member in DI.
    assert (HD : pm_home pm d = HReg r).
    { rewrite Pm. cbn [allocated_placement pm_home]. unfold temp_home,key_pm_loc. unfold kept in DH. now rewrite DH,Dst. }
    assert (Single : List.length (rraw_load (context x) t k d) = 1%nat).
    { destruct (load_decode _ _ _ _ _ _ Width Dst) as (line & op & -> & _). reflexivity. }
    rewrite Single,Nat.add_1_r in End. rewrite <- Inventory in DI.
    refine (payload_segment md a hs ge (cuts os md) (rep os md (inv w md os a ge)) c entry (fn x) (lowered x)
      (context x) st st locals cs (b_label b) ins (trail ++ extra) rest (b_jump b) m fuel u v K ro arrays _ cap
      q addr (operand_size z) Read 1 q addr delta d t k z r (S (start os x)) Plan Ctx Width Dst DI _ HD
      (saved_destination _ _ _ _ _ _ Ctx Dst) State eq_refl eq_refl _ Heap Root (or_introl eq_refl) Q
      (Z.le_refl _) Pass Last (rt_refl _ _ _) Ghost Q (eq_sym Exact) Payload _).
    + intros k' J. change (In (d,k') (pm_temps pm)) in J. rewrite Inventory in DI,J.
      exact (LocatedCuts.unique_class _ _ _ _ Unique J DI).
    + intros s OldBody. apply scratch_body; auto.
    + intros next out More [_ [last ->]] State' [Mem [Callers [Origin' [Mapping Keep]]]] [Eff [results [Steps Flow]]].
      rewrite End,Cut'. apply leaf. split; [now apply Site'|]. constructor; try assumption.
      * destruct Reach as (ticks & init & first & Negative & Start & Run).
        exists ticks,init,first. split; [exact Negative|]. split; [exact Start|eapply rt_trans; eassumption].
      * exact (replay_local _ _ _ _ _ _ _ Program Ready History Steps).
      * unfold backed. rewrite Mapping. exact Map.
      * apply running; [|exists entry; eapply keep_frame; [exact Ready|exact Active|exact State'|exact Eff]|exact Begin].
        split; [reflexivity|]. split; [exact Objects|]. split; [exact Neg|discriminate].
      * eapply private_roots; [exact Ready|exact Active|exact State'|exact Roots|exact Eff|discriminate|discriminate|].
        intros K' ro' Meta Before.
        destruct (SelectForwardKeep.follow_body _ _ _ _ _ _ K' ro' u Valid Plain Reads Env Ready Path Strip Before) as [_ Current'].
        eapply local_demands; [exact Valid|exact Plain|exact Reads|exact Env|exact Ready|exact Reach|exact Steps|exact Flow|
          exact State|exact State'|exact Meta|exact Mem|exact Current'].
  - assert (Size : access_size_align (XWidth t) = (operand_size z,1)).
    { destruct t; try discriminate; injection Width as <-; reflexivity. }
    rewrite Size in Pass. cbn [fst snd] in Pass.
    assert (DataOK : store_operand pm (context x) k d).
    { destruct d as [d| |]; [|exact I|discriminate]. unfold store_value in Data.
      rewrite !andb_true_iff in Data. destruct Data as [[DI DH] Dreg].
      destruct (nm_find d _) as [dst|] eqn:Dst; [|discriminate]. exists dst. split; [exact Dst|].
      split; [rewrite Inventory; now apply temp_member|]. rewrite Pm. cbn [allocated_placement pm_home].
      unfold temp_home,key_pm_loc. unfold kept in DH. now rewrite DH,Dst. }
    destruct (suspended_at _ _ _ _ _ _ _ _ Active) as [ls [Chain Callers]].
    pose proof (area _ _ _ _ _ _ _ _ Active _ _ Plan Ctx) as Room.
    destruct (written_live _ _ _ _ _ _ _ _ z Heap Root Pass) as (obj & Kept & Found & Alive & Low & High).
    refine (store_payload md a hs ge (cuts os md) (rep os md (inv w md os a ge)) c (fn x) (context x)
      st st locals cs (b_label b) ins (trail ++ extra) rest (b_jump b) m fuel u v K ro arrays _ cap q addr
      (operand_size z) 1 q addr delta d t k z (S (start os x)) entry ls Width Class DataOK Chain Body Frame Room
      eq_refl eq_refl _ Heap Root (Doomed.raw_access_uses _ _ _ _ _ Raw) Q (Z.le_refl _) Pass Last (rt_refl _ _ _) Ghost Q
      (eq_sym Exact) (Typed _ _ Ready Reach) Payload Nonempty _ _ _).
    + intros OldBody. apply scratch_body; auto.
    + intros i Between. apply Interior. lia.
    + intros _ y Reserved. pose proof (protected_at _ _ _ _ _ _ _ _ H y
        (SelectRuntime.protect_reserved _ _ _ _ _ _ _ Reserved) _ _ Kept Found) as [Away _]. unfold operand_size. lia.
    + intros val out next More Saved State' Mapping Store Allowed.
      destruct (SelectForwardKeep.follow_body _ _ _ _ _ _ K ro u Valid Plain Reads Env Ready Reach More Current) as [Later Now].
      destruct (store_after w md os a x c entry st locals cs (b_label b) lead ins rest (b_jump b) m fuel u out K ro arrays ls st
        (get_reg S64 RAX v) z val _ obj Ready Plan Ctx Active Body Chain Callers H Parents Free Saved State' Mapping
        Store Kept Found Alive Low High Now) as [After Resident].
      rewrite End,Cut'. apply leaf. split; [now apply Site'|]. constructor; try assumption.
      * exact (replay_local _ _ _ _ _ _ _ Program Ready History More).
      * unfold backed. rewrite Mapping. exact Map.
      * apply running; [|now exists entry|exact Begin]. split; [reflexivity|]. split; [exact Objects|]. split; [exact Neg|discriminate].
Qed.
End File.
