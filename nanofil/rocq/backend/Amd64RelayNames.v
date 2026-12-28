(** We compute the answers the reuse pass needs
    from its name index. Every store reads its own
    check exactly once. The loaded word is another
    input to the store, so its uses must stay out
    of the count for the check. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate.
From Backend Require Import CheckReuse PizlonatePollProof Amd64Patch Amd64Overlay Amd64OverlayNames
  Amd64CopyLoop Amd64Relay.
From Backend Require CheckReuseProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition checked_relay d ws := relay_loop (relay_load d ++ relay_checks 1 (Derived :: ws)).
Definition relay_index d ws := build_names_info (checked_relay d ws).

Definition relay_field to := ChangeAt to LongField 0.

Lemma relay_store_defs i ws :
  flat_map inst_temp_defs (relay_checks i ws) =
    flat_map inst_temp_defs (inserted i (map relay_field ws)).
Proof.
  revert i. induction ws as [|to ws IH]; [reflexivity|].
  intro i. cbn [relay_checks inserted map flat_map relay_check store_check
    inst_temp_defs relay_use store_use app]. now rewrite IH.
Qed.

Lemma relay_store_uses q i ws :
  let reader := fun op => mem (numbered q) (inst_uses op) in
  List.length (filter reader (relay_checks i ws)) =
    List.length (filter reader (inserted i (map relay_field ws))).
Proof.
  intro reader. revert i. induction ws as [|[] ws IH]; intro i; [reflexivity| |].
  all: cbn [relay_checks inserted map filter];
    change (reader (relay_check i _)) with false;
    change (reader (store_check i _)) with false;
    change (reader (relay_use (numbered i))) with
      (name_eqb (numbered q) (numbered i) || false);
    change (reader (store_use i _)) with (name_eqb (numbered q) (numbered i) || false);
    destruct (name_eqb _ _ || false); cbn [List.length]; now rewrite IH.
Qed.

Lemma relay_pointers d ws to :
  count_of (ni_defs (relay_index d ws))
    (match to with Base => TAtom "p" | Derived => TAtom "a" end) = 1%nat.
Proof.
  unfold relay_index. rewrite CheckReuseProof.build_def_count.
  unfold temp_defs, checked_relay.
  cbn [relay_loop relay_trip relay_load fn_params fn_blocks map flat_map
       b_phis b_insts app inst_temp_defs].
  rewrite app_nil_r, flat_map_app.
  match goal with
  | |- context[filter ?p _] =>
    assert (Empty : forall i, filter p (flat_map inst_temp_defs
        (relay_checks i (Derived :: ws))) = [])
  end.
  { generalize (Derived :: ws). intros xs. induction xs as [|e xs IH]; [reflexivity|].
    intro i. destruct to; apply IH. }
  cbn [filter]. rewrite filter_app, Empty. destruct to; reflexivity.
Qed.

Theorem relay_one_reader d ws q :
  1 <= q < 2 + Z.of_nat (List.length ws) ->
  single_proof (relay_index d ws) (numbered q) = true.
Proof.
  intro Range. unfold single_proof, relay_index.
  rewrite CheckReuseProof.build_def_count, CheckReuseProof.build_use_count.
  unfold temp_defs, CheckReuseProof.readers, checked_relay.
  cbn [relay_loop relay_trip relay_load fn_params fn_blocks map flat_map
       b_phis b_insts app inst_temp_defs].
  rewrite !app_nil_r, flat_map_app.
  assert (Different : name_eqb (numbered q) (TAtom "chk0") = false).
  { change (TAtom "chk0") with (numbered 0).
    rewrite numbered_equal by lia. apply Z.eqb_neq. lia. }
  destruct (counter_pair q 1 (map relay_field (Derived :: ws)) ltac:(lia) ltac:(lia))
    as [Defs Uses].
  assert (Inside : counter_in q 1 (map relay_field (Derived :: ws)) = true).
  { unfold counter_in. rewrite length_map, andb_true_iff, Z.leb_le, Z.ltb_lt.
    cbn [List.length]. lia. }
  rewrite Inside in Defs, Uses. rewrite <- relay_store_defs in Defs.
  rewrite <- relay_store_uses in Uses.
  cbn [filter fst snd inst_uses value_temps flat_map app mem].
  change (mem (numbered q) [TAtom "chk0"]) with (name_eqb (numbered q) (TAtom "chk0") || false).
  rewrite !Different.
  set (ops := relay_checks 1 (Derived :: ws)) in *.
  change ((List.length (filter (fun dk => name_eqb (numbered q) (fst dk))
                   (flat_map inst_temp_defs ops ++ flat_map inst_temp_defs copy_count)) =? 1)%nat &&
          (List.length (filter (fun op => mem (numbered q) (inst_uses op)) (ops ++ copy_count))
                  =? 1)%nat = true).
  rewrite !filter_app, !length_app, Defs, Uses. reflexivity.
Qed.

(** ## Tracking the two pointers

    Only the [[flight]] from p to the derived pointer
    changes the base index. The walk that follows it
    finds the same root for both addresses and reports
    the exact displacement. *)

Definition relay_counts d ws :=
  fold_left (fun m dk => inc_count m (fst dk)) (temp_defs (checked_relay d ws)) nm_empty.

Lemma relay_counts_eq d ws :
  ni_defs (relay_index d ws) = relay_counts d ws.
Proof.
  unfold relay_index, build_names_info. destruct (fold_left _ _ (_,0%nat)). reflexivity.
Qed.

Lemma relay_roots d ws to :
  base_of (relay_index d ws) (operand to) = (operand Base, delta d to).
Proof.
  pose proof (relay_pointers d ws Base) as BaseCount.
  pose proof (relay_pointers d ws Derived) as DerivedCount.
  rewrite relay_counts_eq in BaseCount, DerivedCount.
  unfold relay_index, build_names_info. fold (relay_counts d ws).
  cbn [checked_relay relay_loop relay_trip fn_blocks b_insts relay_load app
       fold_left flight_offset].
  change (name_eqb (TAtom "p") (TAtom "p")) with true.
  cbn beta iota zeta in *.
  rewrite BaseCount, DerivedCount. cbn [Nat.eqb andb].
  rewrite fold_left_app.
  match goal with
  | |- context[fold_left ?scan (relay_checks 1 (Derived :: ws)) (?m,?c)] =>
    assert (NoMore : forall xs i, fold_left scan (relay_checks i xs) (m,c) = (m,c))
  end.
  { intros xs. induction xs as [|e xs IH]; [reflexivity|]. intro i. apply IH. }
  rewrite NoMore. destruct to; [reflexivity|].
  change ((operand Base, d + 0) = (operand Base, d)). now rewrite Z.add_0_r.
Qed.
