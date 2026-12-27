(** The frame allocator forms a range by finding the first and
    last touches of a [[temporary]]. We prove that it puts those
    endpoints in order and includes every point between a pair
    of explicit uses or definitions. *)

From Stdlib Require Import ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps.
From Backend Require Import Amd64Lowering Order Plan Fuse Liveness FrameSlots Abi Regs RegsProof
  Amd64Layout Amd64Survives Amd64AllocatedState Amd64AllocatedSpill
  Amd64AllocatedFrame Amd64AllocatedChoice Amd64AllocatedOverlap
  Amd64AllocatedTouches Amd64AllocatedPoints.
From Backend Require CheckGuardProof.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The endpoints of a range

    We recover the name and both table entries from each range.
    The sort at the end of the pass keeps only records that came
    from those entries. *)

Definition computed_ranges ps bs :=
  temp_ranges ps bs (sort temp_compare (frame_temps ps bs)).

Local Lemma range_points ps bs rs r :
  computed_ranges ps bs = Some rs -> In r rs ->
  In (rg_name r) (map fst (frame_temps ps bs)) /\
  forall lin lout x, temp_liveness bs = Some (lin,lout) ->
    touched (rg_name r) x (touch_log ps bs lin lout) ->
    rg_start r <= x <= rg_stop r.
Proof.
  unfold computed_ranges, temp_ranges.
  destruct (temp_liveness bs) as [[lin lout]|] eqn:Live; [|discriminate].
  destruct (all_some _ _) as [raw|] eqn:Ranges; [|discriminate].
  intros Done Here. injection Done as <-. apply CheckGuardProof.sort_members in Here.
  destruct (all_some_out _ _ _ _ Ranges Here) as [pair [At Found]].
  apply CheckGuardProof.sort_members in At.
  fold (touch_log ps bs lin lout) in Found.
  destruct (nm_find _ _) as [start|] eqn:Lo in Found; [|discriminate].
  destruct (nm_find _ _) as [stop|] eqn:Hi in Found; [|discriminate].
  destruct (class_pool _) in Found; [|discriminate].
  injection Found as <-. split; [exact (in_map fst _ _ At)|].
  intros lin' lout' x Eq. injection Eq as <- <-.
  exact (touch_bounds ps bs lin lout (fst pair) x start stop Lo Hi).
Qed.

(** Even a dead definition supplies a point between the endpoints.
    No liveness assumption is needed for this ordering. *)
Theorem ranges_ordered ps bs rs :
  computed_ranges ps bs = Some rs ->
  forall r, In r rs -> rg_start r <= rg_stop r.
Proof.
  intros Done r Here.
  destruct (range_points _ _ _ _ Done Here) as [Def Cover].
  destruct (definition_touch _ _ _ Def) as [x Point].
  unfold computed_ranges, temp_ranges in Done.
  destruct (temp_liveness bs) as [[lin lout]|] eqn:Live in Done; [|discriminate].
  specialize (Cover _ _ _ Live (Point lin lout)). lia.
Qed.

(** ## Values needed after an instruction

    The destination itself supplies a touch at the instruction.
    An older temporary may instead have a definition earlier
    in the block and a use later on. The two touches may also
    belong to different blocks. *)

Definition spans_point ts n x :=
  exists a b, touched n a ts /\ touched n b ts /\ a <= x <= b.

Lemma spans_here ts n x :
  touched n x ts -> spans_point ts n x.
Proof. intro Here. exists x,x. split; [exact Here|]. split; [exact Here|lia]. Qed.

Theorem ranges_cover_point ps bs rs lin lout r x :
  temp_liveness bs = Some (lin,lout) ->
  computed_ranges ps bs = Some rs -> In r rs ->
  spans_point (touch_log ps bs lin lout) (rg_name r) x ->
  rg_start r <= x <= rg_stop r.
Proof.
  intros Live Done Here [a [b [A [B Bounds]]]].
  destruct (range_points _ _ _ _ Done Here) as [_ Cover].
  pose proof (Cover _ _ _ Live A). pose proof (Cover _ _ _ Live B). lia.
Qed.

Definition live_at f x (live : name -> Prop) :=
  forall bs lin lout,
    fused_blocks (fn_params f) (fn_blocks f) = Some bs ->
    temp_liveness bs = Some (lin,lout) ->
    forall n, live n -> spans_point (touch_log (body_params f) bs lin lout) n x.

Lemma live_overlap f x live :
  live_at f x live -> overlap f x live.
Proof.
  intros Active bs rs Fused _ Ranges. split.
  - exact (ranges_ordered _ _ _ Ranges).
  - intros r Here Needed.
    assert (Done : computed_ranges (body_params f) bs = Some rs) by exact Ranges.
    unfold temp_ranges in Ranges.
    destruct (temp_liveness bs) as [[lin lout]|] eqn:Live; [|discriminate].
    exact (ranges_cover_point _ _ _ _ _ _ _ Live Done Here
      (Active _ _ _ Fused Live _ Needed)).
Qed.

(** The selected assignment has room for the write at this
    point. Its spill offsets come directly from the compiled
    frame, including any reuse of an earlier slot. *)
Theorem live_spills sy f plan rc :
  lower_function sy f = Some plan -> locals_sized plan ->
  context_selection sy f plan rc ->
  let '(tm,cm,ns,_) := number_func_blocks (fn_blocks f)
    (number_params (body_params f) (nm_empty, ZMap.empty class, [], O)) in
  let names := rev' ns in
  exists rm, accepted_map f plan tm cm rm /\ value_homes rc names cm rm /\
    forall ds after x,
      (forall i, In i (ds ++ after) -> value_index cm i) ->
      live_at f x (live_names names (ds ++ after)) ->
      unmapped_slot_ok rm (computed_slot_of rc names) ds after.
Proof.
  intros Lower Locals Selected.
  pose proof (selected_spills _ _ _ _ Lower Locals Selected) as Spills.
  destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct Spills as [rm [Map [Homes Safe]]].
  exists rm. split; [exact Map|]. split; [exact Homes|].
  intros ds after x Typed Active. exact (Safe ds after x Typed (live_overlap _ _ _ Active)).
Qed.
