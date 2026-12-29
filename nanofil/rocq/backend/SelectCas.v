(** A caller can replace an integer only if it still has the expected
    value. Whether the comparison succeeds or fails, [[cas]] returns
    the old integer and keeps the caller's pointers intact. *)

From Stdlib Require Import List ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64File Amd64Checks Amd64AllocatedHome Amd64RawStore Located LocatedAllocation LocatedTyped
  SelectRep SelectFile Gimso EmitInst SelectRetained SelectScalar SelectFragment Emit
  Amd64Compiled Amd64StaticUsesLines Amd64Labels Amd64EmitListing SelectLayout SelectDriver
  Amd64AuditCompiler Amd64AuditEffect Amd64Survives SelectMoves SelectLoadForm
  SelectWindows SelectAccessSetup SelectAccessRun SelectAccessPath SelectAccessSource
  SelectLoad SelectReturn SelectStoreForm SelectStoreLine SelectStore Amd64CmpXchg SelectCasForm SelectCasSegment
  SelectLet SelectCompare SelectFootprint SelectInv SelectLiteral.
From Backend Require SelectMap SelectMapActive SelectMapOuter.
From Backend Require SelectSuspended LocatedCuts LocatedFrameDemand SelectLocalKeep SelectLocalHeapWrite.
Import ListNotations.
Local Open Scope Z_scope.
Section File.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (hs : nat -> nat -> havoc).
Let lo := layout_of md.

Theorem cas_run {result : FileCall.exit_contract} (Failure : FileCall.accepts_failure result) :
  SelectRuntime.honest w rt -> validated md -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands lo l) ->
  run_family w md os a ge hs (result:=result) fam_cas.
Proof.
  intros Honest Valid Built Labels Typed x c l pc u Ok Site Cut _ Inv.
  destruct (access_site true cas_item os md x Ok) as (ord & eb & off & e & Act & Test & Empty & Original).
  destruct (cas_shape x e Test) as (p & side & n & al & d & k & t & expected & new & Good & Lines & Source).
  destruct Site as (X & Fn & Listing & Match). unfold matches in Match. rewrite Act in Match.
  assert (Here : pc = start os x /\ instruction_at x ord eb off e (lf_at (lc_frame l))).
  { destruct (lf_at _) as [|name [pred|]|]; try contradiction. destruct Match as [Here|[R _]]; [exact Here|].
    rewrite Empty in R. contradiction. }
  clear Match. destruct Here as [Start Site].
  pose proof Inv as [Ready Outside Origin Path Replay Map Phase Roots Program Locals].
  destruct Phase as [inner fr st cs fuel pc u Frame _ _ _ _|l pc u Control [entry Active] _|l pc u r z Resume _ _].
  - destruct Site as (b & pre & g & post & _ & _ & _ & _ & _ & Point & _).
    unfold call_frame in Frame. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks (call_function inner)); [discriminate|].
    injection Frame as <-. cbn [lc_frame placed lf_at fr_at] in Point. destruct (variadic_func _); discriminate.
  - subst pc. destruct l as [[f st locals doom pt] cs m fuel].
    destruct Control as (Doom & Objects & Neg & _).
    cbn [lc_frame lc_callers lf_fn lf_at lf_locals lf_doomed] in Fn,Doom,Objects,Site. subst f doom.
    pose proof (here _ _ _ _ _ _ _ _ Active) as Rep. pose proof (bounds_at _ _ _ _ _ _ _ _ Active) as Bounds.
    pose proof (instruction_position os _ _ _ _ _ _ Act Site) as Pos.
    pose proof (position_lines _ _ _ _ _ Listing _ _ _ Pos) as Placed.
    destruct Site as (b & pre & g & post & B & E & Aligned & Prefix & Pick & Point & _).
    destruct (original_interval true _ _ _ _ _ _ _ _ Aligned Prefix Pick (Original _ B)) as [Chunk All].
    destruct (Source _ Chunk) as (q & old & Src & Size).
    destruct (access_interval true _ p p None q side n Write al old (Let d k (RawCas t 0) [Tmp q;expected;new]) All Src ltac:(destruct k; exact I))
      as (prior & lead & gap & locs & trail & Code & Lead & Gap & Skip & Trail & Count & Used).
    destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At.
    pose proof (valid_function_temps _ _ Valid At) as Unique.
    assert (Q : In (q,A) (function_temps (fn x))).
    { apply in_or_app. right. apply in_flat_map. exists b. split; [now apply nth_error_In in B|]. apply in_or_app. right.
      apply in_flat_map. exists (original_guard q p side n Write al prior). split; [|now left].
      rewrite (proj1 (proj2 (proj2 Aligned))),flat_map_app. apply in_or_app. left. apply in_or_app. right.
      cbn [flat_map]. rewrite Code. apply in_or_app. left. apply in_or_app. right.
      now left. }
    assert (Next : aligned (lowered x) b eb ((pre ++ [g]) ++ post)) by (now rewrite <- app_assoc).
    destruct (suffix_site os md x X Listing ord b eb (pre ++ [g]) post B E Next)
      as ([Cut' Begin] & extra & rest & Tail & Extra & Site').
    rewrite <- app_assoc in Tail. cbn [app] in Tail. rewrite Code,Tail,<- app_assoc in Point.
    set (raw := Let d k (RawCas t 0) [Tmp q;expected;new]). set (check := original_guard q p side n Write al prior).
    set (ins := check :: locs ++ raw :: (trail ++ extra) ++ rest).
    assert (Pt : pt = Exec (b_label b) (lead ++ ins) (b_jump b)).
    { rewrite Point. unfold ins,check,raw. cbn [prefix_code app];
        repeat (rewrite <- app_assoc; cbn [app]); reflexivity. }
    clear Point. subst pt.
    assert (End : (start os x + List.length (emitted x))%nat =
      (S (List.length (before_block os (index x) (fn x) (lowered x) (context x) ord)) +
       List.length (flat_map (reinst_lines (context x) (eb_label eb)) (flat_map chosen (pre ++ [g]))))%nat).
    { unfold start,emitted. rewrite Act,flat_map_app,Prefix,flat_map_app,length_app.
      cbn [flat_map]. rewrite Pick,app_nil_r. cbn [flat_map]. rewrite app_nil_r. lia. }
    assert (Interior : forall j, (start os x < j < start os x + List.length (emitted x))%nat -> cuts os md j = false).
    { intros j Range. apply (window_interior os md x (start os x) j Built X (Nat.le_refl _)).
      unfold window. rewrite Empty,Nat.sub_diag. exact Range. }
    assert (Eq : emitted x = checked_lines (context x) p None side n Write al (rraw_cas (context x) t k d expected new)).
    { unfold emitted. rewrite Act. apply Lines. }
    rewrite Eq in Interior,End,Placed.
    unfold cas_ok in Good. cbn zeta in Good.
    destruct (integer_cas t k) as [z|] eqn:Width; [|discriminate].
    destruct (nm_find d _) as [reg|] eqn:Reg; [|discriminate].
    destruct (slot _ _) as [slotP|] eqn:Slot; [|discriminate].
    rewrite !andb_true_iff, !Z.eqb_eq, Bool.eqb_true_iff in Good.
    destruct Good as [[[[[[[[[[[Base Frame] Kind] Span] Align] PI] PH] DI] DH] Dest] Expected] New].
    apply temp_member in PI,DI. apply kind_member in Kind.
    assert (Class : exists half, k = int_class half) by
      (destruct t as [| |[]],k; try discriminate; first [now exists true|now exists false]).
    destruct Class as [half ->]. change (temp_is_w (context x) d = class_eqb (int_class half) W) in Dest.
    replace (class_eqb (int_class half) W) with half in Dest by (destruct half; reflexivity).
    set (pm := lo_place lo (fn x)).
    assert (Pm : pm = allocated_placement (fn x) (lowered x) (context x)).
    { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
    assert (Inventory : pm_temps pm = function_temps (fn x)) by now rewrite Pm.
    assert (LP : pm_lower pm p = HSlot slotP).
    { rewrite Pm. cbn [allocated_placement pm_lower]. unfold lower_home,key_pm_loc.
      unfold kept in PH. now rewrite PH,Slot. }
    assert (Home : pm_home pm d = HReg reg).
    { rewrite Pm. cbn [allocated_placement pm_home]. unfold temp_home,key_pm_loc,kept in *. now rewrite DH,Reg. }
    assert (DataOK : forall arg, store_value x arg (int_class half) = true -> store_operand pm (context x) c entry u (int_class half) arg).
    { intros arg Data. apply (store_home x pm c entry u _ arg Pm Bounds Data). intros name src ofs Member Place.
      eapply (slots _ _ _ _ _ _ _ _ Active _ _ name src ofs Plan Ctx); cbn [lc_frame lf_fn];
        rewrite <- Pm; [exact Member|now left]. }
    assert (Ghost : pm_home pm q = HGhost q false).
    { rewrite Pm. cbn [allocated_placement pm_home]. unfold temp_home. destruct (has_home _ _ _) eqn:H; [|reflexivity].
      exfalso. exact (LocatedFrameDemand.proof_absent _ (lowered x) _ _ Unique H (or_introl eq_refl) Q). }
    set (cur := cursor (fn x) st locals cs (b_label b) ins (b_jump b) m fuel).
    assert (Use : In p (next_uses (lf_at (lc_frame cur)))).
    { exact (checked_use pm p p None gap q side n Write al prior (locs ++ raw :: (trail ++ extra) ++ rest) (b_label b) (b_jump b) eq_refl). }
    pose proof Path as Initial. destruct Path as (ticks & init & first & Negative & Start & Path).
    assert (Reach : reached md ge c cur).
    { exists ticks,init,first. split; [exact Negative|]. split; [exact Start|]. eapply SelectLiveness.append_core; [exact Path|now apply skip_locations]. }
    rewrite <- Inventory in PI,Q,DI.
    pose proof (Typed _ _ Ready Reach p P Use PI) as Operand.
    assert (Body : body pm (context x) entry st u).
    { pose proof Rep as (pl & rc & Plan' & Ctx' & Body).
      cbn [lc_frame lf_fn lf_store] in Plan',Ctx',Body. rewrite Plan in Plan'. injection Plan' as <-.
      rewrite Ctx in Ctx'. injection Ctx' as <-. exact Body. }
    destruct (read_base a c lo x pm entry st u p slotP None 0 Pm PH Base PI LP Body Operand eq_refl Bounds)
      as (baseAddr & cap & Input & Lower & Bits & Fits & Move).
    { intros ofs Place. eapply (slots _ _ _ _ _ _ _ _ Active _ _ p P ofs Plan Ctx);
        cbn [lc_frame lf_fn]; rewrite <- Pm; [exact PI|now left]. }
    assert (Access : slot_access (context x) c entry m u slotP S64 Read).
    { apply slot_accessible; [exact Bounds| |exact (proj1 (body_frame _ _ _ _ _ Body))].
      eapply (slots _ _ _ _ _ _ _ _ Active _ _ p P slotP Plan Ctx); cbn [lc_frame lf_fn]; rewrite <- Pm; [exact PI|now right]. }
    assert (U : forall n k j, In (n,k) (pm_temps pm) -> In (n,j) (pm_temps pm) -> j = k).
    { rewrite Inventory. intros name cls j I J. exact (LocatedCuts.unique_class _ _ _ _ Unique J I). }
    assert (Last : prepared_insts (trail ++ extra) = []).
    { unfold prepared_insts in *. now rewrite flat_map_app,Trail,Extra. }
    destruct Roots as (K & ro & arrays & Ret & Excluded & Old & Parents & Scanned & Free). pose proof Program as (_ & Plain & Reads & Env).
    pose proof (SelectMapActive.active_shape _ _ _ _ a c entry (cursor (fn x) st locals cs (b_label b) (lead ++ ins) (b_jump b) m fuel) u K ro arrays Valid Ready (SelectRuntime.linked_origins _ _ Honest)
      Map At Active Ret (proj1 Scanned)) as Shape.
    pose proof (local_locations ge lo [] (fn x) st locals cs (b_label b) lead ins (b_jump b) m fuel Lead) as Strip.
    destruct (SelectForwardKeep.follow_body _ _ _ _ _ _ K ro u Valid Plain Reads Env Ready Initial Strip Old) as [_ Current].
    rewrite Inventory in PI. destruct (named_operand w md rt K m ro u (lc_frame cur) p _ slotP Honest (proj1 Current) PI Use Bits LP) as [Root Link].
    assert (H : retained_on w md c cur u K ro arrays) by (destruct Ret; constructor; assumption).
    destruct (suspended_at _ _ _ _ _ _ _ _ Active) as [ls [Chain Callers]].
    pose proof (area _ _ _ _ _ _ _ _ Active _ _ Plan Ctx) as Room.
    refine (cas_segment Failure os md x a hs ge (rep os md (inv w md os a ge)) w c st locals cs (b_label b)
      lead locs (trail ++ extra) rest (b_jump b) m fuel u p baseAddr slotP cap n al (start os x)
      q d half t expected new z reg entry ls K ro arrays side prior Built Labels X Frame Kind Width Reg Dest DI
      (fun j => U _ _ j DI) Home (saved_destination _ _ _ _ _ _ Ctx Reg) (DataOK _ Expected) (DataOK _ New)
      Lead Skip Last Q (fun j => U _ _ j Q) Ghost Size Span Align (Move _) Fits Slot Access Input Lower
      Root Link
      (report_at w md os a c entry _ u K m ro (lc_frame cur) p _ slotP _ _ _ _
        Ready Active Plan Ctx Body (proj1 Current) PI Use Bits LP) (conj Count (fun _ => conj Program (conj Ready
        (conj Reach (replay_local _ _ _ _ _ _ _ Program Ready Replay Strip)))))
      H Chain Body Room _ Placed Interior _).
    { intros next More. apply (Typed _ _ Ready). exists ticks,init,first. split; [exact Negative|].
      split; [exact Start|]. eapply SelectLiveness.append_core; [|exact More]. eapply SelectLiveness.append_core; [exact Path|now apply skip_locations]. }
    intros last v addr hit val obj next More Saved State Mapping Store Kept Found Alive Low High.
    destruct (SelectForwardKeep.follow_body _ _ _ _ _ _ K ro u Valid Plain Reads Env Ready Reach More Current) as [Later Live].
    assert (Aftermath : active_frame w md os a c entry next v /\ resident w md c next v /\
      SelectLocalKeep.local_words (context x) (allocated_placement (fn x) (lowered x) (context x)) entry u v).
    { destruct hit.
      - exact (store_after w md os a x c entry st locals cs (b_label b) lead ins rest (b_jump b) m fuel u v K ro arrays ls last
          addr z val _ obj Ready Plan Ctx Active Body Chain Callers H Parents Scanned Shape Free Saved State Mapping Store Kept Found
          Alive Low High Live Excluded).
      - refine (protected_after w md os a x c entry st locals cs (b_label b) lead ins rest (b_jump b) m fuel u v K ro arrays ls last m
          Ready Plan Ctx Active Body Chain Callers Parents Scanned Shape Free Saved State Mapping eq_refl _ _ Live Excluded).
        + intros y _. now rewrite Store.
        + split.
          * eapply retained_change; [exact Ready| |exact Mapping|intros y _; now rewrite Store,Mapping].
            destruct H; constructor; assumption.
          * split; [now rewrite Store|intros y _; now rewrite Store,Mapping]. }
    destruct Aftermath as (After & Resident & Words).
    rewrite End, Cut'. apply leaf. split.
    + now apply Site'.
    + constructor; try assumption.
      * exact (replay_local _ _ _ _ _ _ _ Program Ready (replay_local _ _ _ _ _ _ _ Program Ready Replay Strip) More).
      * unfold backed. rewrite Mapping. exact Map.
      * apply running; [|now exists entry|exact Begin]. split; [reflexivity|]. split; [exact Objects|]. split; [exact Neg|discriminate].
      * eapply SelectLocalHeapWrite.heap_write; [exact Locals| |exact Plan|exact Ctx|exact Room|exact Words| |exact Excluded|exact Kept|exact Found|destruct hit; reflexivity|].
        -- intro Top. pose proof (continuation _ _ _ _ _ _ _ _ Active) as Cont. subst cs. exact Cont.
        -- exact (access_declarations lead p p None gap q side n Write al prior locs raw (trail ++ extra) rest Lead Gap Skip Last I).
        -- intros y Away. destruct hit; [|now split]. split; [|reflexivity]. unfold store_bytes. cbn [m_bytes].
           destruct ((addr <=? y) && (y <? addr + operand_size z)) eqn:Inside; [|reflexivity].
           rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in Inside. lia.
  - subst pc. destruct Resume as (y & Y & R & Bound). pose proof (resume_bound os md _ _ R).
    destruct (file_apart os md x y Built X Y) as [->|[A|A]]; unfold finish in *; lia.
Qed.

End File.
