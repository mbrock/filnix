(** A derived pointer still needs space in the frame
    even when every store has been redirected to the
    argument. We read the two live ranges from the
    allocator's own list of uses and definitions. The
    addition reads one pointer and defines the other at
    the same point, so they cannot share a slot. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Order Plan Fuse Liveness FrameSlots Abi
  Amd64Patch Amd64PatchFuse Amd64PatchPlan Amd64Overlay Amd64OverlayFinal Amd64OverlayFuse
  Amd64AllocatedFrame Amd64AllocatedTouches Amd64EmitRanges.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Lemma touch_extension ins j acc :
  exists next extra, inst_touches ins j acc = (next,extra ++ acc).
Proof.
  revert j acc. induction ins as [|i ins IH]; intros j acc.
  - exists j,[]. reflexivity.
  - change (exists next extra,
      inst_touches ins (j+1)
        ((TouchPlain (map fst (finst_defs i)),j) :: (TouchPlain (finst_uses i),j) :: acc) =
      (next, extra ++ acc)).
    destruct (IH (j+1) ((TouchPlain (map fst (finst_defs i)),j) ::
      (TouchPlain (finst_uses i),j) :: acc)) as (next & extra & Run).
    exists next,(extra ++ [(TouchPlain (map fst (finst_defs i)),j);
                           (TouchPlain (finst_uses i),j)]).
    now rewrite <- app_assoc.
Qed.

Definition first_points ns :=
  [(TouchPlain [TAtom "p"],0); (TouchLiveIn ns,1); (TouchPlain [],1);
   (TouchPlain [TAtom "p"],2); (TouchPlain [],2);
   (TouchPlain [TAtom "p";TAtom "p"],3); (TouchPlain [TAtom "a"],3)].

(** The first store and pointer addition already force
    both slots. No choice of later instructions can
    separate the two ranges. Widening the first check
    leaves all the same temporaries in use. *)
Definition derived_body n x d tail := patch_check n x :: FPlain (flight d) :: tail.
Definition derived_blocks n x d tail :=
  [mkFBlock (TAtom "entry") [] (derived_body n x d tail) JRetVoid].

Lemma derived_points n x d tail lin lout :
  exists ns rest,
    rev' (touch_log patch_params (derived_blocks n x d tail) lin lout) = first_points ns ++ rest.
Proof.
  set (ns := nsubtract (names_at lin (TAtom "entry")) []).
  destruct (touch_extension tail 4 (rev (first_points ns)))
    as (next & extra & Run).
  exists ns.
  change (exists rest, rev'
    ((TouchLiveOut (nsubtract (names_at lout (TAtom "entry")) []),
      fst (inst_touches tail 4 (rev (first_points ns)))) ::
     (TouchPlain [],fst (inst_touches tail 4 (rev (first_points ns)))) ::
     snd (inst_touches tail 4 (rev (first_points ns)))) =
    first_points ns ++ rest).
  rewrite Run. unfold rev'. rewrite <- rev_alt. cbn [rev snd fst].
  rewrite rev_app_distr, rev_involutive, <- !app_assoc. eexists. reflexivity.
Qed.


Lemma derived_endpoints n x d tail lin lout :
  let ts := touch_log patch_params (derived_blocks n x d tail) lin lout in
  exists a b c,
    nm_find (TAtom "p") (first_touches false (rev' ts)) = Some 0 /\
    nm_find (TAtom "p") (first_touches true ts) = Some b /\
    nm_find (TAtom "a") (first_touches false (rev' ts)) = Some a /\
    nm_find (TAtom "a") (first_touches true ts) = Some c /\
    0 < a <= 3 /\ 3 <= b.
Proof.
  intro ts. destruct (derived_points n x d tail lin lout) as (ns & rest & Start). fold ts in Start.
  assert (P : touched (TAtom "p") 3 ts).
  { exists [TAtom "p";TAtom "p"]. split; [|now left].
    apply in_rev. rewrite rev_alt. fold (rev' ts). rewrite Start.
    apply in_or_app. left. cbn [first_points In]. tauto. }
  assert (A : touched (TAtom "a") 3 ts).
  { exists [TAtom "a"]. split; [|now left].
    apply in_rev. rewrite rev_alt. fold (rev' ts). rewrite Start.
    apply in_or_app. left. cbn [first_points In]. tauto. }
  destruct (touched_lookup true _ _ _ P) as (b & LastP).
  destruct (touched_lookup true _ _ _ A) as (c & LastA).
  assert (FirstP : nm_find (TAtom "p") (first_touches false (rev' ts)) = Some 0).
  { rewrite Start, Amd64AllocatedTouches.scan. reflexivity. }
  pose proof (touch_bounds _ _ _ _ _ _ _ _ FirstP LastP P) as Bound.
  assert (FirstA : exists a, nm_find (TAtom "a") (first_touches false (rev' ts)) =
                            Some a /\ 0 < a <= 3).
  { rewrite Start, Amd64AllocatedTouches.scan.
    cbn [first_points app find Amd64AllocatedTouches.mentions fst].
    destruct (existsb (name_eqb (TAtom "a")) ns).
    - exists 1. split; [reflexivity|lia].
    - exists 3. split; [reflexivity|lia]. }
  destruct FirstA as (a & At & Range).
  exists a,b,c. repeat split; try assumption; lia.
Qed.


(** ## Two slots in one pool

    The parameter starts at zero. The other pointer
    starts later and overlaps it at point three. The
    allocator has to open a second slot when it encounters
    the later range. *)

Definition over_slots :=
  mkSlots [(TAtom "a",(PoolPointer,1));(TAtom "p",(PoolPointer,0))] 0 2 0.

Lemma overlapping_pointers a b c :
  0 < a <= b ->
  allocate (Order.sort range_compare
    [mkRange a c PoolPointer (TAtom "a");mkRange 0 b PoolPointer (TAtom "p")]) =
    over_slots.
Proof.
  intros [Late Overlap].
  set (p := mkRange 0 b PoolPointer (TAtom "p")).
  set (q := mkRange a c PoolPointer (TAtom "a")).
  assert (F : range_compare p q = Datatypes.Lt).
  { unfold p,q,range_compare. cbn [rg_start].
    now rewrite (proj2 (Z.compare_lt_iff _ _) Late). }
  assert (R : range_compare q p = Datatypes.Gt).
  { unfold p,q,range_compare. cbn [rg_start].
    now rewrite (proj2 (Z.compare_gt_iff _ _) Late). }
  unfold Order.sort, msort, merge.
  cbn [fold_left push_run merge_runs merge merge_steps List.length Nat.add].
  rewrite ?F,?R. cbn [merge_steps List.length Nat.add dedup]. rewrite ?F, ?R.
  unfold allocate. cbn [fold_left p q rg_pool rg_start rg_stop reuse_slot fst snd].
  rewrite (proj2 (Z.ltb_ge _ _) Overlap). reflexivity.
Qed.

Lemma derived_slots n x d tail :
  temp_slots patch_params (derived_blocks n x d tail) [(TAtom "a",P);(TAtom "p",P)] =
    Some over_slots.
Proof.
  destruct (returning_liveness (TAtom "entry") [] (derived_body n x d tail)
    JRetVoid eq_refl) as (lin & lout & Live).
  fold (derived_blocks n x d tail) in Live.
  destruct (derived_endpoints n x d tail lin lout) as (a & b & c & P0 & P1 & A0 & A1 & S & E).
  unfold temp_slots,temp_ranges. rewrite Live.
  cbn [all_some fst snd].
  fold (touch_log patch_params (derived_blocks n x d tail) lin lout).
  rewrite P0,P1,A0,A1.
  exact (f_equal (@Some slots) (overlapping_pointers a b c ltac:(lia))).
Qed.

Definition over_frame :=
  mkFrame [KStorage PoolPointer 0; KStorage PoolPointer 1; KThread; KAux]
    [KLower (KStorage PoolPointer 0); KLower (KStorage PoolPointer 1)]
    [(KTmp (TAtom "a"), KStorage PoolPointer 1);
     (KLower (KTmp (TAtom "a")), KLower (KStorage PoolPointer 1));
     (KTmp (TAtom "p"), KStorage PoolPointer 0);
     (KLower (KTmp (TAtom "p")), KLower (KStorage PoolPointer 0))].

Definition over_payload := [KTmp (TAtom "a"); KTmp (TAtom "p")].

Definition no_new_storage i :=
  finst_defs i = [] /\
  match i with FPlain (LocalAlloc _ _) => False | _ => True end.

Lemma derived_layout n x d tail :
  Forall no_new_storage tail ->
  frame_of [] patch_params (derived_blocks n x d tail) Registers =
    Some (over_frame,over_payload,0).
Proof.
  intro Plain.
  assert (Temps : frame_temps patch_params (derived_blocks n x d tail) =
                  [(TAtom "p",P);(TAtom "a",P)]).
  { unfold frame_temps.
    cbn [derived_blocks patch_params map flat_map derived_body patch_check
         fb_phis fb_insts finst_defs fst snd app].
    assert (Empty : flat_map finst_defs tail = []).
    { induction Plain as [|i tail [Nil _] _ IH]; [reflexivity|].
      cbn [flat_map]. now rewrite Nil, IH. }
    now rewrite Empty. }
  unfold frame_of. fold (frame_temps patch_params (derived_blocks n x d tail)). rewrite Temps.
  change (sort temp_compare [(TAtom "p",P);(TAtom "a",P)]) with
    ([(TAtom "a",P);(TAtom "p",P)]).
  unfold temp_storage. rewrite derived_slots.
  cbn [derived_blocks derived_body patch_check flat_map fb_insts fb_phis app flight].
  clear Temps. induction Plain as [|i tail [_ Local] _ IH]; [reflexivity|].
  destruct i; try exact IH. destruct i; try exact IH. contradiction.
Qed.

Lemma over_layout x d fs :
  frame_of [] patch_params (over_fblocks x d fs) Registers =
    Some (over_frame,over_payload,0).
Proof.
  apply (derived_layout 8 x d (map field_reuse fs)).
  induction fs; constructor; [now split|assumption].
Qed.

Definition over_plan x d fs :=
  mkPlan (TAtom "patch") (TAtom "export") RVoid 1065 over_frame Registers
    (fast_params patch_params) over_payload (over_pblocks x d fs) patch_object 0 [].

Lemma over_public x d fs : public_object (over_function x d fs) = Some patch_object.
Proof. unfold public_object. rewrite over_fixed. reflexivity. Qed.

Theorem over_lower sy x d fs :
  valid (over_module x d fs) = Some true ->
  lower_function sy (over_function x d fs) = Some (over_plan x d fs).
Proof.
  intro Valid. pose proof (over_bounds _ _ _ Valid) as Fits.
  unfold lower_function, body_params.
  rewrite (over_fused_blocks x d fs Fits), over_public, over_fixed, over_sites_empty.
  cbn [over_function fn_params fn_ret map fst return_protocol].
  rewrite (eq_refl : signature RVoid [P] = Some 1065).
  rewrite (eq_refl : return_protocol RVoid = Some Registers).
  change [(P,TAtom "p")] with patch_params. rewrite over_layout, over_pblocks_lower.
  reflexivity.
Qed.
