(** Where did the pointers that a function needs after a load come
    from? The load writes just one [[root]] slot. We work backwards
    to show that the function already needed the pointers in every
    other slot it will read. *)

From Stdlib Require Import List ZArith.
From Nanofil Require Import Term Syntax Semantics Validate Dominance.
From Backend Require Import Plan Fuse Located LocatedAllocation LocatedLive
  LocatedNeed LocatedCuts LocatedSharedCaps SelectAccessPath SelectAccessSource.
Import ListNotations.
Local Open Scope Z_scope.

Lemma earlier_need md f b prefix rest j n D : valid md = Some true -> In (IFunc f) md ->
  ready f D (Exec b (prefix ++ rest) j) -> needed f (Exec b rest j) n ->
  ~ In n (flat_map (fun i => map fst (inst_temp_defs i)) prefix) ->
  needed f (Exec b (prefix ++ rest) j) n.
Proof.
  intros V M. revert D. induction prefix as [|i tail IH]; intros D R Need Free; [exact Need|].
  cbn [flat_map] in Free. rewrite in_app_iff in Free.
  eapply carry; [exact R|apply instr| |tauto]. eapply IH; [|exact Need|tauto].
  eapply route_ready; [exact V|exact M|exact R|apply instr].
Qed.

(** The compiler can combine three instructions into one load. The
    first computes an address without saving it in a slot. The second
    checks that address. Only the last one saves a pointer. *)
Theorem pointer_earlier md f pm b p ptr delta lead gap locs trail rest j q d n e off D side prior :
  let raw := Let d P (RawLoadPointer 0 [AuxRead;LowerResolve;AddressRead]) [Tmp q] in
  let check := original_guard q ptr side 8 Read 8 prior in
  let ins := lead ++ prefix_code p ptr delta gap (check :: locs ++ raw :: trail ++ rest) in
  valid md = Some true -> In (IFunc f) md -> ready f D (Exec b ins j) ->
  prepared_insts lead = [] -> prepared_insts gap = [] -> prepared_insts locs = [] -> prepared_insts trail = [] ->
  folded pm p ptr delta -> In (q,A) (function_temps f) -> pm_lower pm d = HSlot off ->
  In (n,P) (function_temps f) -> needed f (Exec b rest j) n -> pm_lower pm n = HSlot e -> e <> off ->
  needed f (Exec b ins j) n.
Proof.
  intros raw check ins V M R Lead Gap Skip Trail Fold Q Dest N Need Slot Ne.
  set (defs := fun i => map fst (inst_temp_defs i)).
  assert (Empty : forall xs, prepared_insts xs = [] -> flat_map defs xs = []).
  { induction xs as [|i xs IH]; [reflexivity|]. destruct i; try discriminate. apply IH. }
  assert (NotQ : n <> q).
  { intro Eq. subst n. pose proof (unique_class _ _ _ _ (valid_function_temps _ _ V M) Q N). discriminate. }
  assert (NotD : n <> d) by congruence.
  unfold ins in *. destruct delta as [z|].
  - destruct Fold as (_ & _ & _ & Ghost). assert (NotPtr : n <> ptr) by congruence.
    pose proof (earlier_need md f b (lead ++ access_flight p ptr z :: gap ++ check :: locs ++ raw :: trail) rest j n D V M) as Back.
    repeat (rewrite <- app_assoc in Back; cbn [app] in Back). apply Back; [exact R|exact Need|].
    fold defs. rewrite flat_map_app,(Empty _ Lead). cbn [flat_map]. rewrite flat_map_app,(Empty _ Gap).
    cbn [flat_map]. rewrite flat_map_app,(Empty _ Skip). cbn [flat_map]. rewrite (Empty _ Trail). simpl. intuition congruence.
  - pose proof (earlier_need md f b (lead ++ check :: locs ++ raw :: trail) rest j n D V M) as Back.
    repeat (rewrite <- app_assoc in Back; cbn [app] in Back). apply Back; [exact R|exact Need|].
    fold defs. rewrite flat_map_app,(Empty _ Lead). cbn [flat_map]. rewrite flat_map_app,(Empty _ Skip).
    cbn [flat_map]. rewrite (Empty _ Trail). simpl. intuition congruence.
Qed.
