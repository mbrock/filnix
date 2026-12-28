(** The function can load a word many times, but it
    needs storage for just two temporaries. The frame
    allocator finds the first and last uses of each.
    Since a pointer and a scalar use different slot
    pools, their relative lifetimes do not affect the
    layout. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Order Plan Fuse Liveness FrameSlots Abi
  Amd64Patch Amd64WordMoves Amd64MovesFuse Amd64EmitReuse Amd64EmitOrder
  Amd64PatchFuse Amd64AllocatedFrame Amd64EmitRanges Amd64PatchPlan Amd64AllocatedTouches.
From Stdlib Require Import Sorting.Sorted.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition pointer_temp := (TAtom "p",P).
Definition value_temp := (TAtom "y",L).

Lemma move_temps n s d ms :
  exists ts, frame_temps patch_params (move_blocks n (moves s d ms)) =
    pointer_temp :: value_temp :: ts /\ Forall (eq value_temp) ts.
Proof.
  unfold frame_temps.
  cbn [move_blocks patch_params map flat_map move_fused move_check moves move_reuse
       direction word_access fb_phis fb_insts finst_defs fst snd app].
  rewrite app_nil_r. eexists. split; [reflexivity|].
  induction ms as [|[[] z] ms IH]; [constructor| |exact IH].
  constructor; [reflexivity|exact IH].
Qed.

Lemma value_run ts :
  Forall (eq value_temp) ts ->
  in_order temp_compare (value_temp :: ts) /\
  dedup temp_compare (value_temp :: ts) = [value_temp].
Proof.
  intro Same. induction Same as [|t ts <- _ [Ordered Dedup]].
  - split; [repeat constructor|reflexivity].
  - split; [|exact Dedup].
    constructor; [exact Ordered|]. constructor; [discriminate|].
    now apply StronglySorted_inv in Ordered as [_ ?].
Qed.

Lemma move_sorted n s d ms :
  Order.sort temp_compare (frame_temps patch_params (move_blocks n (moves s d ms))) =
    [pointer_temp;value_temp].
Proof.
  destruct (move_temps n s d ms) as (ts & Temps & Same).
  destruct (value_run _ Same) as [Ordered Dedup].
  unfold Order.sort. rewrite Temps, msort_ordered.
  - change (pointer_temp :: dedup temp_compare (value_temp :: ts) =
              [pointer_temp;value_temp]). now rewrite Dedup.
  - constructor; [exact Ordered|]. constructor; [discriminate|].
    eapply Forall_impl; [|exact Same]. intros t <-. discriminate.
Qed.

(** ## Slot assignment

    One range belongs to each pool. The proof covers
    both possible orders in which the allocator can visit
    the ranges. *)

Definition move_slots :=
  mkSlots [(TAtom "p",(PoolPointer,0));(TAtom "y",(PoolScalar,0))] 1 1 0.

Lemma mixed_slots a b c e :
  allocate (Order.sort range_compare
    [mkRange a b PoolPointer (TAtom "p");mkRange c e PoolScalar (TAtom "y")]) = move_slots.
Proof.
  set (p := mkRange a b PoolPointer (TAtom "p")).
  set (y := mkRange c e PoolScalar (TAtom "y")).
  assert (Order : range_compare p y = Datatypes.Lt /\ range_compare y p = Datatypes.Gt \/
                  range_compare p y = Datatypes.Gt /\ range_compare y p = Datatypes.Lt).
  { unfold p, y, range_compare. cbn [rg_start rg_stop rg_pool].
    rewrite (Z.compare_antisym c a), (Z.compare_antisym e b).
    destruct (Z.compare c a), (Z.compare e b); first [now left|now right]. }
  unfold Order.sort, msort, merge.
  cbn [fold_left push_run merge_runs merge merge_steps List.length Nat.add].
  destruct Order as [[F R]|[F R]]; rewrite F;
    cbn [merge_steps List.length Nat.add dedup]; rewrite ?F, ?R; reflexivity.
Qed.

Lemma move_slots_ready n s d ms :
  temp_slots patch_params (move_blocks n (moves s d ms)) [pointer_temp;value_temp] =
    Some move_slots.
Proof.
  destruct (returning_liveness (TAtom "entry") [] (move_fused n (moves s d ms))
    JRetVoid eq_refl) as (lin & lout & Live).
  fold (move_blocks n (moves s d ms)) in Live.
  destruct (move_temps n s d ms) as (ts & Temps & Same).
  pose proof (touch_endpoints patch_params (move_blocks n (moves s d ms)) lin lout) as Found.
  destruct (Found (TAtom "p") ltac:(rewrite Temps; now left)) as (a & b & Fp & Lp).
  destruct (Found (TAtom "y") ltac:(rewrite Temps; right; now left)) as (c & e & Fy & Ly).
  unfold temp_slots, temp_ranges. rewrite Live.
  cbn [pointer_temp value_temp all_some fst snd].
  fold (touch_log patch_params (move_blocks n (moves s d ms)) lin lout).
  rewrite Fp, Lp, Fy, Ly. exact (f_equal (@Some slots) (mixed_slots a b c e)).
Qed.

Definition move_frame :=
  mkFrame [KStorage PoolScalar 0; KStorage PoolPointer 0; KThread; KAux]
    [KLower (KStorage PoolPointer 0)]
    [(KTmp (TAtom "p"), KStorage PoolPointer 0);
     (KLower (KTmp (TAtom "p")), KLower (KStorage PoolPointer 0));
     (KTmp (TAtom "y"), KStorage PoolScalar 0)].

Definition move_payload := [KTmp (TAtom "p"); KTmp (TAtom "y")].

Lemma move_layout n s d ms :
  frame_of [] patch_params (move_blocks n (moves s d ms)) Registers =
    Some (move_frame,move_payload,0).
Proof.
  unfold frame_of. fold (frame_temps patch_params (move_blocks n (moves s d ms))).
  rewrite move_sorted. unfold temp_storage. rewrite move_slots_ready.
  cbn [move_blocks move_fused move_check flat_map fb_insts fb_phis app].
  unfold moves. induction ms as [|[[] z] ms IH]; [reflexivity|exact IH|exact IH].
Qed.

Definition move_plan n ms :=
  mkPlan (TAtom "patch") (TAtom "export") RVoid 1065 move_frame Registers
    (fast_params patch_params) move_payload (move_pblocks n ms) patch_object 0 [].

Lemma move_public n s d ms : public_object (move_function n s d ms) = Some patch_object.
Proof. unfold public_object. rewrite move_fixed. reflexivity. Qed.

Theorem moves_lower sy n s d ms :
  valid (move_module n s d ms) = Some true -> n <= 2147483647 ->
  lower_function sy (move_function n s d ms) = Some (move_plan n (moves s d ms)).
Proof.
  intros Valid Hi. destruct (moves_bounded _ _ _ _ Valid) as [Lo Good].
  unfold lower_function, body_params.
  rewrite (moves_fused n s d ms (conj Lo Hi) Good), move_public, move_fixed.
  rewrite move_sites_empty.
  cbn [move_function fn_params fn_ret map fst return_protocol].
  rewrite (eq_refl : signature RVoid [P] = Some 1065).
  rewrite (eq_refl : return_protocol RVoid = Some Registers).
  change [(P,TAtom "p")] with patch_params. rewrite move_layout.
  rewrite move_pblocks_lower. reflexivity.
Qed.
