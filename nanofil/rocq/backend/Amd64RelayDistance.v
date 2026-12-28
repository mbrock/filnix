(** The optimizer consults two different indexes to
    decide whether an address is close enough to an
    earlier one. We connect a count of one in the
    first index to a lookup in the second. This lets
    us calculate the distance without reconstructing
    a list of every temporary in the loop. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate ValidFast.
From Backend Require Import CheckReuse PizlonatePollProof Amd64Patch Amd64Overlay Amd64OverlayNames
  Amd64CopyLoop Amd64Relay Amd64RelayNames Amd64TwinValid.
From Backend Require CheckReuseProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma once_definition f x :
  count_of (ni_defs (build_names_info f)) x = 1%nat ->
  lookup x (single_definitions_fast f) = lookup x (all_defs f).
Proof.
  rewrite CheckReuseProof.build_def_count, single_definitions_fast_eq,
    CheckReuseProof.lookup_single, CheckReuseProof.lookup_rows.
  rewrite <- CheckReuseProof.rows_length,
    <- (CheckReuseProof.rows_length_keys _ _ _ (CheckReuseProof.definition_keys f)).
  destruct (CheckReuseProof.rows x (all_defs f)) as [|v [|v' vs]]; [discriminate|reflexivity|discriminate].
Qed.

Definition relay_once d ws := single_definitions_fast (checked_relay d ws).

Definition sees_flight once d :=
  lookup (TAtom "p") once = Some DParam /\
  lookup (TAtom "a") once = Some (DInst (flight d)).

Lemma relay_sees d ws : sees_flight (relay_once d ws) d.
Proof.
  unfold sees_flight, relay_once. split.
  - rewrite once_definition; [reflexivity|exact (relay_pointers d ws Base)].
  - rewrite once_definition; [reflexivity|exact (relay_pointers d ws Derived)].
Qed.

Lemma flight_end once fuel lo hi : lookup (TAtom "p") once = Some DParam ->
  guard_chain_go once fuel (operand Base) lo hi = [(operand Base,(lo,hi))].
Proof.
  intro Root. destruct fuel; [reflexivity|]. cbn [operand guard_chain_go]. now rewrite Root.
Qed.

Lemma flight_root once d : sees_flight once d ->
  guard_chain once (operand Base) = [(operand Base,(0,0))].
Proof. intros [Root _]. now apply flight_end. Qed.

Lemma flight_chain once d :
  sees_flight once d -> -2^63 <= d < 2^63 ->
  guard_chain once (operand Derived) =
    [(operand Derived,(0,0)); (operand Base,(d,d))].
Proof.
  intros [Root Shift] Range.
  unfold guard_chain. generalize 63%nat. intro fuel.
  cbn [operand guard_chain_go]. rewrite Shift.
  change ((operand Derived,(0,0)) ::
    match offset_interval once (Const d) L with
    | Some (lo,hi) => guard_chain_go once fuel (operand Base) lo hi
    | None => []
    end = [(operand Derived,(0,0)); (operand Base,(d,d))]).
  unfold offset_interval. cbn [oi]. rewrite literal_delta by exact Range.
  cbn [fst]. now rewrite flight_end.
Qed.

Lemma flight_distances once d :
  sees_flight once d -> -2^63 <= d < 2^63 ->
  pointer_distance once (operand Base) (operand Base) = Some 0 /\
  pointer_distance once (operand Derived) (operand Base) = Some d /\
  pointer_distance once (operand Base) (operand Derived) = Some (-d).
Proof.
  intros Seen Range. unfold pointer_distance.
  rewrite (flight_root once d Seen), (flight_chain once d Seen Range).
  destruct Seen as [Root Shift]. cbn [operand first_some exact_base once_has].
  unfold once_has. rewrite Root, Shift, !Z.eqb_refl.
  change (Some 0 = Some 0 /\ Some (d - 0) = Some d /\ Some (0 - d) = Some (-d)).
  rewrite Z.sub_0_r, Z.sub_0_l. repeat split.
Qed.
