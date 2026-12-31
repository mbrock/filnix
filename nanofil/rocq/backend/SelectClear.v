(** A pointer store can call the collector between the [[check]] and
    the write. When the source is a temporary, the processor reloads
    its [[lower]] after the call. The program either reports a failed
    check or resumes with the field and its shadow updated together. *)

From Stdlib Require Import List ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64File Amd64Checks Amd64AllocatedHome Amd64RawLoad Located LocatedAllocation LocatedTyped
  SelectRep SelectFile Gimso EmitInst SelectRetained SelectScalar SelectFragment Emit
  Amd64Compiled Amd64StaticUsesLines Amd64Labels Amd64EmitListing SelectLayout SelectDriver
  Amd64AuditCompiler Amd64AuditEffect Amd64Survives SelectMoves SelectLoadForm
  SelectWindows SelectAccessSetup SelectAccessRun SelectAccessPath SelectAccessSource
  SelectLoad SelectLet SelectCompare SelectFootprint SelectInv SelectTerms
  SelectClearForm SelectClearTrace SelectClearSegment SelectClearPayload SelectClearStep.
From Backend Require LocatedCuts LocatedFrameDemand SelectPollPath.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope Z_scope.
Section CallerMode.
Context {allow_locals : bool}.

Section File.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (hs : nat -> nat -> havoc).
Let lo := layout_of md.

Theorem pointer_store_run_by (mode : routing a) {result : FileCall.exit_contract} (Failure : FileCall.accepts_failure result) atomic (accept : plan_item -> value -> bool) :
  (forall x val, accept x val = true -> stored_source x val) ->
  SelectRuntime.honest w rt -> validated md -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands lo l) ->
  preserving_by w md os a ge allow_locals mode (result:=result) (fun x => pointer_store_form atomic (accept x) x).
Proof.
  intros Accept Honest Valid Built Labels Typed x c l pc u Ok Site Cut Machine Inv.
  destruct (clear_site os md x _ _ Built Ok) as (ord & eb & off & e & p & n & idx & side & Act & Good & Accepted & Empty & Original & Lines & Source).
  destruct Site as (X & Fn & Listing & Match). unfold matches in Match. rewrite Act in Match.
  assert (Here : pc = start os x /\ instruction_at x ord eb off e (lf_at (lc_frame l))).
  { destruct (lf_at _) as [|name [pred|]|]; try contradiction. destruct Match as [Here|[R _]]; [exact Here|].
    rewrite Empty in R. contradiction. }
  clear Match. destruct Here as [Start Site].
  pose proof Inv as [Ready Outside Origin Path Replay Map Phase Roots Program Locals Bank].
  destruct Phase as [inner fr st cs fuel pc u Frame Load Seed Incoming Before|l pc u Control [entry Active] _|l pc u r z Resume _ _|].
  4: { destruct Site as (b & pre & g & post & _ & _ & _ & _ & _ & Point & _). discriminate. }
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
    destruct (Source _ Chunk) as (q & old & Src).
    destruct (access_interval true _ p p None q side 8 Write 8 old (RawStorePointer 0 n (Tmp q) (pointer_effects atomic)) All Src I)
      as (prior & lead & gap & locs & trail & Code & Lead & Gap & Skip & Trail & Count & _).
    cbn [prefix_code] in Code.
    destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At.
    pose proof (valid_function_temps _ _ Valid At) as Unique.
    assert (Q : In (q,A) (function_temps (fn x))).
    { apply in_or_app. right. apply in_flat_map. exists b. split; [now apply nth_error_In in B|]. apply in_or_app. right.
      apply in_flat_map. exists (original_guard q p side 8 Write 8 prior). split; [|now left].
      rewrite (proj1 (proj2 (proj2 Aligned))),flat_map_app. apply in_or_app. left. apply in_or_app. right.
      cbn [flat_map]. rewrite Code. apply in_or_app. left. apply in_or_app. right.
      now left. }
    assert (Next : aligned (lowered x) b eb ((pre ++ [g]) ++ post)) by (now rewrite <- app_assoc).
    destruct (suffix_site os md x X Listing ord b eb (pre ++ [g]) post B E Next)
      as ([Cut' Begin] & extra & rest & Tail & Extra & Site').
    rewrite <- app_assoc in Tail. cbn [app] in Tail. rewrite Code,Tail,<- app_assoc in Point.
    set (raw := RawStorePointer 0 n (Tmp q) (pointer_effects atomic)).
    set (check := original_guard q p side 8 Write 8 prior).
    set (ins := check :: locs ++ raw :: (trail ++ extra) ++ rest).
    assert (Pt : pt = Exec (b_label b) (lead ++ ins) (b_jump b)).
    { rewrite Point. unfold ins,check,raw.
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
    assert (Eq : emitted x = checked_lines (context x) p None side 8 Write 8
      (store_lines atomic (context x) (b_label b) idx n p)).
    { unfold emitted. rewrite Act,(proj1 Aligned),Lines. destruct atomic; cbn [store_lines pointer_effects Validate.atomic_store_effects flat_map].
      - now rewrite app_nil_r.
      - unfold helper_lines,clear_lines. rewrite <- flat_map_app. reflexivity. }
    rewrite Eq in Interior,End,Placed.
    unfold clear_ok in Good. cbn zeta in Good.
    rewrite !andb_true_iff in Good. destruct Good as [[[Saved Kind] Poll] Spare].
    pose proof Saved as Place. unfold saved_source in Place. cbn zeta in Place.
    rewrite !andb_true_iff in Place. destruct Place as [[PI PH] Place].
    destruct (slot (rc_cx (context x)) (KLower (KTmp p))) as [slotP|] eqn:Slot; [|discriminate].
    apply temp_member in PI. apply kind_member in Kind.
    set (pm := lo_place lo (fn x)).
    assert (Pm : pm = allocated_placement (fn x) (lowered x) (context x)).
    { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
    assert (Inventory : pm_temps pm = function_temps (fn x)) by now rewrite Pm.
    assert (LP : pm_lower pm p = HSlot slotP).
    { rewrite Pm. cbn [allocated_placement pm_lower]. unfold lower_home. unfold kept in PH. now rewrite PH,Slot. }
    rewrite <- Pm in Poll,Spare.
    assert (Ghost : pm_home pm q = HGhost q false).
    { rewrite Pm. cbn [allocated_placement pm_home]. unfold temp_home. destruct (has_home _ _ _) eqn:H; [|reflexivity].
      exfalso. exact (LocatedFrameDemand.proof_absent _ (lowered x) _ _ Unique H (or_introl eq_refl) Q). }
    set (cur := cursor (fn x) st locals cs (b_label b) ins (b_jump b) m fuel).
    assert (Use : In p (next_uses (lf_at (lc_frame cur)))) by
      exact (SelectAccessPath.checked_use pm p p None [] q side 8 Write 8 prior (locs ++ raw :: (trail ++ extra) ++ rest) (b_label b) (b_jump b) eq_refl).
    pose proof Program as (_ & Plain & Reads & Env).
    destruct Roots as (K & ro & arrays & H & Excluded & [Live _] & Wait & Scanned & Free).
    pose proof (local_locations ge lo [] (fn x) st locals cs (b_label b) lead ins (b_jump b) m fuel Lead) as Strip.
    destruct (SelectPollPath.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env Ready Path Strip Live) as (_ & Reach & Current).
    rewrite <- Inventory in PI,Q.
    pose proof (Typed _ _ Ready Reach p P Use PI) as Operand.
    assert (Body : body pm (context x) entry st u).
    { pose proof Rep as (pl & rc & Plan' & Ctx' & Body).
      cbn [lc_frame lf_fn lf_store] in Plan',Ctx',Body. rewrite Plan in Plan'. injection Plan' as <-.
      rewrite Ctx in Ctx'. injection Ctx' as <-. exact Body. }
    destruct Operand as (word & Input & Bits & _).
    change (read_temp pm st p P = Some word) in Bits. pose proof Bits as Read.
    unfold read_temp in Read. destruct (st (pm_home pm p)) as [[addr| |]| |]; try discriminate.
    destruct (st (pm_lower pm p)) as [| |cap] eqn:Lower; try discriminate. injection Read as <-.
    assert (Access : slot_access (context x) c entry m u slotP S64 Read).
    { apply slot_accessible; [exact Bounds| |exact (proj1 (body_frame _ _ _ _ _ Body))].
      eapply (slots _ _ _ _ _ _ _ _ Active _ _ p P slotP Plan Ctx); cbn [lc_frame lf_fn]; rewrite <- Pm; [exact PI|now right]. }
    assert (U : forall n k j, In (n,k) (pm_temps pm) -> In (n,j) (pm_temps pm) -> j = k).
    { rewrite Inventory. intros name cls j I J. exact (LocatedCuts.unique_class _ _ _ _ Unique J I). }
    assert (Last : prepared_insts (trail ++ extra) = []).
    { unfold prepared_insts in *. now rewrite flat_map_app,Trail,Extra. }
    assert (HereHeap : retained_on w md c cur u K ro arrays) by (destruct H; now constructor).
    refine (clear_segment_by Failure w md os a mode ge (region_post m (rep os md (inv_by w md os a ge allow_locals mode))) x c entry st locals cs (b_label b)
      lead locs (trail ++ extra) rest (b_jump b) m fuel u K ro arrays p addr slotP atomic cap q n (b_label b) idx (start os x) side prior
      Program Honest Built Labels X At Ready Outside Reach Machine Plan Ctx Poll Kind Active Body Map HereHeap Current Wait Scanned Free
      Excluded Locals Spare Slot Access Saved PI LP Input Lower Bits Lead Skip Last Q Ghost (fun k => U _ _ k Q)
      (conj Count (fun _ => conj Program (conj Ready (conj Reach (replay_local _ _ _ _ _ _ _ Program Ready Replay Strip))))) Placed Interior
      (Accept _ _ Accepted) (fun z => Typed c z Ready) _).
    intros last t value tag next More Back State Resident Private.
    destruct (SelectPollPath.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env Ready Reach More Current) as (_ & Later & _).
    rewrite End, Cut'. apply as_tree, SelectRun.leaf. split; [destruct atomic; reflexivity|]. split.
    + now apply Site'.
    + constructor; try assumption.
      * exact (replay_local _ _ _ _ _ _ _ Program Ready (replay_local _ _ _ _ _ _ _ Program Ready Replay Strip) More).
      * apply running; [|now exists entry|exact Begin]. split; [reflexivity|]. split; [exact Objects|].
        split; [exact Neg|discriminate].
      * unfold balance,SelectBank.spare,SelectBank.base_spare,SelectBank.reserved in *; destruct atomic; exact Bank.
  - subst pc. destruct Resume as (y & Y & R & Bound). pose proof (resume_bound os md _ _ R).
    destruct (file_apart os md x y Built X Y) as [->|[A|A]]; unfold finish in *; lia.
Qed.
Theorem clear_run_by (mode : routing a) {result : FileCall.exit_contract} (Failure : FileCall.accepts_failure result) : SelectRuntime.honest w rt -> validated md -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands lo l) ->
  preserving_by w md os a ge allow_locals mode (result:=result) fam_clear.
Proof.
  apply (pointer_store_run_by mode Failure false (fun _ v => match v with Const _ => true | _ => false end)).
  intros x [| |]; easy.
Qed.

Theorem variable_run_by (mode : routing a) {result : FileCall.exit_contract} (Failure : FileCall.accepts_failure result) : SelectRuntime.honest w rt -> validated md -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands lo l) ->
  preserving_by w md os a ge allow_locals mode (result:=result) fam_variable.
Proof.
  apply (pointer_store_run_by mode Failure false (fun x v => match v with Tmp n => saved_source x n | _ => false end)).
  intros x [| |]; easy.
Qed.

Theorem atomic_store_run_by (mode : routing a) {result : FileCall.exit_contract} (Failure : FileCall.accepts_failure result) : SelectRuntime.honest w rt -> validated md -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands lo l) ->
  preserving_by w md os a ge allow_locals mode (result:=result) fam_atomic_store.
Proof.
  apply (pointer_store_run_by mode Failure true (fun x v => match v with Tmp n => saved_source x n | Const _ => true | Global _ => false end)).
  intros x [| |]; easy.
Qed.
Definition clear_run {result : FileCall.exit_contract} := @clear_run_by (FileRun a hs) result.
Definition variable_run {result : FileCall.exit_contract} := @variable_run_by (FileRun a hs) result.
Definition atomic_store_run {result : FileCall.exit_contract} := @atomic_store_run_by (FileRun a hs) result.
End File.
End CallerMode.
