(** Each extra move makes the live range of the
    buffer and the value temporary one instruction
    longer. It also delays the final counter update.
    We compute these endpoints from the same list of
    uses and definitions that the compiler scans. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Order Plan Fuse Liveness FrameSlots Abi
  Amd64Patch Amd64WordMoves Amd64MovesFuse Amd64EmitReuse Amd64EmitOrder
  Amd64PatchFuse Amd64AllocatedFrame Amd64EmitRanges Amd64PatchPlan Amd64MovesPlan
  Amd64EmitSort Amd64CopyLoop Amd64CopyEvidence Amd64CopyFuse
  Amd64CopyLive Amd64AllocatedTouches.
From Stdlib Require Import Sorting.Sorted.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition copy_log n s d ms :=
  touch_log copy_params (copy_fblocks n (moves s d ms)) (fst copy_live) (snd copy_live).


Definition start_touches :=
  [(TouchPlain [TAtom "p"; TAtom "count"],0);
   (TouchLiveIn [TAtom "count"; TAtom "p"],1);(TouchPlain [],1);
   (TouchPlain [],2);(TouchLiveOut [TAtom "count"],2);
   (TouchLiveIn [],3);(TouchPlain [TAtom "i"],3);
   (TouchPlain [TAtom "p"],4);(TouchPlain [],4);
   (TouchPlain [TAtom "p"],5);(TouchPlain [TAtom "y"],5);
   (TouchPlain [TAtom "y";TAtom "p"],6);(TouchPlain [],6)].

Definition finish_touches q :=
  [(TouchPlain [TAtom "i"],q);(TouchPlain [TAtom "next"],q);
   (TouchPlain [TAtom "next"],q+1);(TouchPlain [TAtom "more"],q+1);
   (TouchPlain [TAtom "more"],q+2);(TouchLiveOut [TAtom "next";TAtom "p"],q+2);
   (TouchLiveIn [],q+3);(TouchPlain [],q+3);(TouchPlain [],q+4);(TouchLiveOut [],q+4)].

Definition one_touch m (j : Z) :=
  [(TouchPlain (finst_uses (move_reuse m)),j);
   (TouchPlain (map fst (finst_defs (move_reuse m))),j)].

Fixpoint many_touches ms j :=
  match ms with
  | [] => []
  | m :: rest => one_touch m j ++ many_touches rest (j+1)
  end.

Definition after_moves j (ms : list move) := j + Z.of_nat (List.length ms).

Lemma touch_moves ms j acc :
  inst_touches (map move_reuse ms) j acc =
    (after_moves j ms,rev (many_touches ms j) ++ acc).
Proof.
  revert j acc. induction ms as [|m ms IH]; intros j acc.
  - unfold after_moves. rewrite Z.add_0_r. reflexivity.
  - cbn [map many_touches]. rewrite rev_app_distr, <- app_assoc.
    replace (after_moves j (m :: ms)) with (after_moves (j+1) ms)
      by (unfold after_moves; cbn [List.length]; lia).
    exact (IH (j+1) (rev (one_touch m j) ++ acc)).
Qed.

Definition count_log (r : Z * list (touch * Z)) :=
  inst_touches (map FPlain copy_count) (fst r) (snd r).

Lemma with_count ms j acc :
  inst_touches (map move_reuse ms ++ map FPlain copy_count) j acc =
    count_log (inst_touches (map move_reuse ms) j acc).
Proof.
  unfold count_log, inst_touches. rewrite fold_left_app.
  destruct (fold_left _ (map move_reuse ms) _). reflexivity.
Qed.

Definition exit_log (r : Z * list (touch * Z)) :=
  let q := fst r in
  [(TouchLiveOut [],q+1+1);(TouchPlain [],q+1+1);(TouchPlain [],q+1);(TouchLiveIn [],q+1);
   (TouchLiveOut [TAtom "next";TAtom "p"],q);(TouchPlain [TAtom "more"],q)] ++ snd r.

Lemma exit_count q ts :
  exit_log (count_log (q,ts)) = rev (finish_touches q) ++ ts.
Proof.
  unfold finish_touches.
  replace (q+2) with (q+1+1) by lia.
  replace (q+3) with (q+1+1+1) by lia.
  replace (q+4) with (q+1+1+1+1) by lia. reflexivity.
Qed.

Lemma copy_log_parts n s d ms :
  copy_log n s d ms =
    rev (finish_touches (after_moves 7 ms)) ++ rev (many_touches ms 7) ++ rev start_touches.
Proof.
  transitivity (exit_log (inst_touches (map move_reuse ms ++ map FPlain copy_count)
    7 (rev start_touches))).
  - reflexivity.
  - now rewrite with_count, touch_moves, exit_count.
Qed.


(** ## Scanning from either end

    A move can mention only the buffer and the word
    temporary. Both a load and a store mention the
    word, so the very last move determines the end
    of its range. *)

Definition at_point_of skip t log :=
  option_map snd (find (Amd64AllocatedTouches.mentions skip (TAtom t)) log).

Lemma outside_moves ms j skip t tail :
  name_eqb (TAtom t) (TAtom "p") = false ->
  name_eqb (TAtom t) (TAtom "y") = false ->
  at_point_of skip t (many_touches ms j ++ tail) = at_point_of skip t tail /\
  at_point_of skip t (rev (many_touches ms j) ++ tail) = at_point_of skip t tail.
Proof.
  intros P0 Y. revert j tail. induction ms as [|m ms IH]; intros j tail; [now split|].
  cbn [many_touches]. rewrite rev_app_distr, <- !app_assoc.
  rewrite (proj2 (IH (j+1) (rev (one_touch m j) ++ tail))).
  assert (Ignore : forall rest,
      at_point_of skip t (one_touch m j ++ rest) = at_point_of skip t rest /\
      at_point_of skip t (rev (one_touch m j) ++ rest) = at_point_of skip t rest).
  { intro rest. unfold at_point_of. destruct m as [[] d].
    - change (one_touch _ j) with
        ([(TouchPlain [TAtom "p"],j);(TouchPlain [TAtom "y"],j)]).
      cbn [app rev find Amd64AllocatedTouches.mentions fst existsb]. now rewrite P0,Y.
    - change (one_touch _ j) with
        ([(TouchPlain [TAtom "y";TAtom "p"],j);(TouchPlain [],j)]).
      cbn [app rev find Amd64AllocatedTouches.mentions fst existsb]. now rewrite P0,Y. }
  split; [rewrite (proj1 (Ignore _)); apply IH|apply Ignore].
Qed.

Lemma last_value_touch ms j tail :
  at_point_of true "y" tail = Some (j-1) ->
  at_point_of true "y" (rev (many_touches ms j) ++ tail) = Some (after_moves j ms - 1).
Proof.
  revert j tail. induction ms as [|m ms IH]; intros j tail Last.
  - unfold after_moves. rewrite Z.add_0_r. exact Last.
  - cbn [many_touches]. rewrite rev_app_distr, <- app_assoc.
    replace (after_moves j (m :: ms)) with (after_moves (j+1) ms)
      by (unfold after_moves; cbn [List.length]; lia).
    apply IH. replace (j+1-1) with j by lia. now destruct m as [[] d].
Qed.


Definition endpoints log t lo hi :=
  nm_find (TAtom t) (first_touches false (rev' log)) = Some lo /\
  nm_find (TAtom t) (first_touches true log) = Some hi.

Theorem copy_endpoints n s d ms :
  let ts := copy_log n s d ms in
  let q := after_moves 7 ms in
  endpoints ts "count" 0 2 /\
  endpoints ts "i" 3 q /\
  endpoints ts "more" (q+1) (q+2) /\
  endpoints ts "next" q (q+2) /\
  endpoints ts "p" 0 (q+2) /\
  endpoints ts "y" 5 (q-1).
Proof.
  intros ts q. unfold ts, endpoints. rewrite copy_log_parts. fold q.
  unfold rev'. rewrite <- rev_alt, !rev_app_distr, !rev_involutive, <- !app_assoc.
  repeat split; rewrite Amd64AllocatedTouches.scan; try reflexivity.
  - change (at_point_of true "count" (rev (many_touches ms 7) ++ rev start_touches) = Some 2).
    rewrite (proj2 (outside_moves ms 7 true "count" _ eq_refl eq_refl)). reflexivity.
  - change (at_point_of false "more" (many_touches ms 7 ++ finish_touches q) = Some (q+1)).
    rewrite (proj1 (outside_moves ms 7 false "more" _ eq_refl eq_refl)). reflexivity.
  - change (at_point_of false "next" (many_touches ms 7 ++ finish_touches q) = Some q).
    rewrite (proj1 (outside_moves ms 7 false "next" _ eq_refl eq_refl)). reflexivity.
  - change (at_point_of true "y" (rev (many_touches ms 7) ++ rev start_touches) = Some (q-1)).
    apply last_value_touch. reflexivity.
Qed.
