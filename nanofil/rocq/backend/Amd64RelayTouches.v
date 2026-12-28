(** We compute how long the loop needs each stack
    slot. The last use of the derived pointer depends
    on the order of stores. We bound it between the
    first store and the countdown, which is enough
    to determine the layout. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Order Plan Fuse Liveness FrameSlots Abi
  Amd64Patch Amd64WordMoves Amd64MovesFuse Amd64EmitReuse Amd64EmitOrder
  Amd64PatchFuse Amd64AllocatedFrame Amd64EmitRanges Amd64PatchPlan Amd64MovesPlan
  Amd64EmitSort Amd64CopyLoop Amd64CopyEvidence Amd64CopyFuse Amd64CopyLive
  Amd64Overlay Amd64OverlayValid Amd64TwinWords Amd64Relay Amd64RelayFuse Amd64RelayLive
  Amd64AllocatedTouches Amd64CopyTouches.
From Stdlib Require Import Sorting.Sorted.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition relay_log d side ws :=
  touch_log copy_params (relay_fblocks d side ws) (fst copy_live) (snd copy_live).

Definition relay_start :=
  [(TouchPlain [TAtom "p"; TAtom "count"],0);
   (TouchLiveIn [TAtom "count"; TAtom "p"],1);(TouchPlain [],1);
   (TouchPlain [],2);(TouchLiveOut [TAtom "count"],2);
   (TouchLiveIn [],3);(TouchPlain [TAtom "i"],3);
   (TouchPlain [TAtom "p"],4);(TouchPlain [TAtom "y"],4);
   (TouchPlain [TAtom "p";TAtom "p"],5);(TouchPlain [TAtom "a"],5);
   (TouchPlain [TAtom "y";TAtom "a"],6);(TouchPlain [],6)].

Definition store_touch to (j : Z) :=
  [(TouchPlain (finst_uses (repeat_word to)),j); (TouchPlain [],j)].

Fixpoint store_log ws j :=
  match ws with
  | [] => []
  | to :: rest => store_touch to j ++ store_log rest (j+1)
  end.

Definition past_stores j (ws : list destination) := j + Z.of_nat (List.length ws).

Lemma past_cons j to ws :
  past_stores j (to :: ws) = past_stores (j+1) ws.
Proof. unfold past_stores. cbn [List.length]. lia. Qed.

Lemma touch_stores ws j acc :
  inst_touches (map repeat_word ws ++ map FPlain copy_count) j acc =
    count_log (past_stores j ws,rev (store_log ws j) ++ acc).
Proof.
  revert j acc. induction ws as [|to ws IH]; intros j acc.
  - unfold past_stores. rewrite Z.add_0_r. reflexivity.
  - cbn [map store_log]. rewrite past_cons, rev_app_distr, <- app_assoc.
    exact (IH (j+1) (rev (store_touch to j) ++ acc)).
Qed.

Lemma relay_log_parts d side ws :
  relay_log d side ws =
    rev (finish_touches (past_stores 7 ws)) ++ rev (store_log ws 7) ++ rev relay_start.
Proof.
  transitivity (exit_log (inst_touches (map repeat_word ws ++ map FPlain copy_count)
    7 (rev relay_start))).
  - reflexivity.
  - now rewrite touch_stores, exit_count.
Qed.

(** ## First and last uses

    Each store uses the loaded word. Only a store
    at the derived pointer keeps that pointer live.
    No store uses the count directly. *)

Lemma outside_stores ws j skip t tail :
  name_eqb (TAtom t) (TAtom "p") = false ->
  name_eqb (TAtom t) (TAtom "a") = false ->
  name_eqb (TAtom t) (TAtom "y") = false ->
  at_point_of skip t (store_log ws j ++ tail) = at_point_of skip t tail /\
  at_point_of skip t (rev (store_log ws j) ++ tail) = at_point_of skip t tail.
Proof.
  intros P0 A Y. revert j tail. induction ws as [|to ws IH]; intros j tail; [now split|].
  cbn [store_log]. rewrite rev_app_distr, <- !app_assoc.
  rewrite (proj2 (IH (j+1) (rev (store_touch to j) ++ tail))).
  assert (Ignore : forall rest,
      at_point_of skip t (store_touch to j ++ rest) = at_point_of skip t rest /\
      at_point_of skip t (rev (store_touch to j) ++ rest) = at_point_of skip t rest).
  { intro rest. unfold at_point_of. destruct to.
    - change (store_touch _ j) with
        ([(TouchPlain [TAtom "y";TAtom "p"],j);(TouchPlain [],j)]).
      cbn [app rev find Amd64AllocatedTouches.mentions fst existsb]. now rewrite P0,Y.
    - change (store_touch _ j) with
        ([(TouchPlain [TAtom "y";TAtom "a"],j);(TouchPlain [],j)]).
      cbn [app rev find Amd64AllocatedTouches.mentions fst existsb]. now rewrite A,Y. }
  split; [rewrite (proj1 (Ignore _)); apply IH|apply Ignore].
Qed.

Lemma last_store ws j tail :
  at_point_of true "y" tail = Some (j-1) ->
  at_point_of true "y" (rev (store_log ws j) ++ tail) = Some (past_stores j ws - 1).
Proof.
  revert j tail. induction ws as [|to ws IH]; intros j tail Last.
  - unfold past_stores. rewrite Z.add_0_r. exact Last.
  - cbn [store_log]. rewrite past_cons, rev_app_distr, <- app_assoc.
    apply IH. replace (j+1-1) with j by lia. now destruct to.
Qed.

Lemma last_address ws j tail prev :
  6 <= prev < j -> at_point_of true "a" tail = Some prev ->
  exists stop, 6 <= stop < past_stores j ws /\
    at_point_of true "a" (rev (store_log ws j) ++ tail) = Some stop.
Proof.
  revert j tail prev. induction ws as [|to ws IH]; intros j tail prev Time Last.
  - exists prev. unfold past_stores. rewrite Z.add_0_r. now split.
  - cbn [store_log]. rewrite past_cons, rev_app_distr, <- app_assoc.
    destruct to.
    + apply IH with (prev := prev); [lia|exact Last].
    + apply IH with (prev := j); [lia|reflexivity].
Qed.

Theorem relay_endpoints d side ws :
  let ts := relay_log d side ws in
  let q := past_stores 7 ws in
  exists stop, 6 <= stop < q /\
  endpoints ts "a" 5 stop /\
  endpoints ts "count" 0 2 /\
  endpoints ts "i" 3 q /\
  endpoints ts "more" (q+1) (q+2) /\
  endpoints ts "next" q (q+2) /\
  endpoints ts "p" 0 (q+2) /\
  endpoints ts "y" 4 (q-1).
Proof.
  intros ts q. unfold ts, endpoints. rewrite relay_log_parts. fold q.
  destruct (last_address ws 7 (rev relay_start) 6 ltac:(lia) eq_refl) as (stop & Time & Last).
  exists stop. split; [exact Time|].
  unfold rev'. rewrite <- rev_alt, !rev_app_distr, !rev_involutive, <- !app_assoc.
  repeat split; rewrite Amd64AllocatedTouches.scan; try reflexivity.
  - exact Last.
  - change (at_point_of true "count" (rev (store_log ws 7) ++ rev relay_start) = Some 2).
    rewrite (proj2 (outside_stores ws 7 true "count" _ eq_refl eq_refl eq_refl)). reflexivity.
  - change (at_point_of false "more" (store_log ws 7 ++ finish_touches q) = Some (q+1)).
    rewrite (proj1 (outside_stores ws 7 false "more" _ eq_refl eq_refl eq_refl)). reflexivity.
  - change (at_point_of false "next" (store_log ws 7 ++ finish_touches q) = Some q).
    rewrite (proj1 (outside_stores ws 7 false "next" _ eq_refl eq_refl eq_refl)). reflexivity.
  - change (at_point_of true "y" (rev (store_log ws 7) ++ rev relay_start) = Some (q-1)).
    apply last_store. reflexivity.
Qed.
