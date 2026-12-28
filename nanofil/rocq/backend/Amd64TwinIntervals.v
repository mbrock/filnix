(** The addition reads the argument at point five and
    defines its result at point eight. The two addresses
    can share one register until a later store needs the
    argument again. We prove that the interval scan detects
    exactly this distinction for either order of candidates. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Order Plan Fuse FrameSlots Abi Asm Layout Regs RegsProof
  Amd64Survives Amd64AllocatedChoice Amd64Patch Amd64PatchPlan
  Amd64PatchBlocks Amd64PatchLive Amd64MovesLive Amd64MovesAllocate
  Amd64Overlay Amd64OverlayFrame Amd64OverlayBlocks Amd64OverlayLive
  Amd64PatchAllocate Amd64TwinWords Amd64TwinBlocks Amd64TwinLive Amd64TwinWeights.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Local Open Scope nat_scope.

Definition address_ranges (free : bool) (lh : ZMap.t ival) :=
  exists p q, nat_ltb p 8 = free /\ 8 <= q /\
    ZMap.this lh =
    ZMap.this (zmap_add_nat 2 (8,q) (zmap_add_nat 0 (0,p) (ZMap.empty ival))).

Lemma extend_base pt free lh :
  8 < pt -> address_ranges free lh ->
  address_ranges false (touch_lo_hi pt 0 lh).
Proof.
  intros Later (p & q & Small & End & Shape).
  destruct lh as [tree bst]. cbn [ZMap.this] in Shape. subst tree.
  exists (nat_max p pt),q. split.
  - apply nat_ltb_false_spec. unfold nat_max.
    destruct (nat_ltb p pt) eqn:Order; [lia|apply nat_ltb_false_spec in Order; lia].
  - split; [exact End|]. unfold touch_lo_hi.
    change (zmap_find_nat O _) with (Some (0,p)).
    cbn beta iota. unfold nat_min. rewrite (proj2 (nat_ltb_spec 0 pt) ltac:(lia)).
    reflexivity.
Qed.

Lemma extend_derived pt free lh :
  8 < pt -> address_ranges free lh ->
  address_ranges free (touch_lo_hi pt 2 lh).
Proof.
  intros Later (p & q & Small & End & Shape).
  destruct lh as [tree bst]. cbn [ZMap.this] in Shape. subst tree.
  exists p,(nat_max q pt). split; [exact Small|]. split.
  - unfold nat_max. destruct (nat_ltb q pt); lia.
  - unfold touch_lo_hi. change (zmap_find_nat 2 _) with (Some (8,q)).
    cbn beta iota. unfold nat_min. rewrite (proj2 (nat_ltb_spec 8 pt) ltac:(lia)).
    reflexivity.
Qed.


Lemma base_still_live x ws : can_share ((Base,x) :: ws) = false.
Proof.
  unfold can_share. cbn [uses_of]. apply Z.eqb_neq.
  pose proof (uses_nonnegative Base ws). lia.
Qed.

Lemma scan_stores first ws free pt lh :
  8 < pt -> address_ranges free lh ->
  exists stop ends,
    scan_rinsts_points (keep_addresses first) pt (map use_destination ws) lh [] =
      (stop,ends,[]) /\ address_ranges (free && can_share ws) ends.
Proof.
  revert free pt lh. induction ws as [|[[|] x] ws IH]; intros free pt lh Late Start.
  - exists pt,lh. split; [reflexivity|now destruct free].
  - rewrite base_still_live, andb_false_r.
    specialize (IH false (S (S (S (S pt)))) _ ltac:(lia)
      (extend_base _ _ _ Late Start)). now destruct first.
  - specialize (IH free (S (S (S (S pt)))) _ ltac:(lia)
      (extend_derived _ _ _ Late Start)). now destruct first.
Qed.

Definition intervals_of keep rbs :=
  build_intervals_blocks keep (build_rb_map rbs (ZMap.empty rblock))
    pointer_in pointer_out [0] true 0 rbs (ZMap.empty (list ival)) [] (ZMap.empty bool).

Theorem address_intervals first ws :
  exists p q, nat_ltb p 8 = can_share ws /\ 8 <= q /\
  intervals_of (keep_addresses first) (separate_blocks ws) =
    (both_intervals (0,p) (8,q),[],ZMap.empty bool).
Proof.
  unfold intervals_of. cbn [separate_blocks build_intervals_blocks rb_insts].
  cbn [separate_requests scan_rinsts_points use_pointer derive_pointer use_address ri_call].
  match goal with
  | |- context[scan_rinsts_points _ ?pt _ ?lh _] =>
    assert (Start : address_ranges true lh) by
      (exists 5,9; split; [reflexivity|split; [lia|now destruct first]]);
    destruct (scan_stores first ws true pt lh ltac:(lia) Start)
      as (stop & ends & Scan & p & q & Free & End & Shape)
  end.
  rewrite Scan. destruct ends as [tree bst]. cbn [ZMap.this] in Shape. subst tree.
  exists p,q. split; [exact Free|]. split; [exact End|now destruct first].
Qed.


(** ## Choosing the register

    If the argument is dead at the addition, both live
    intervals fit in R10. Otherwise the allocator tries
    R10 for the second address and finds it occupied.
    The second address then gets R11. *)

Lemma address_color first p q free :
  nat_ltb p 8 = free ->
  color_candidates (candidate_list first) (both_intervals (0,p) (8,q))
    [] (ZMap.empty bool) (ZMap.empty (list nat)) init_reg_slots (ZMap.empty hreg) =
      assigned first free.
Proof.
  intro Small.
  assert (After : nat_ltb q 0 = false) by (apply nat_ltb_false_spec; lia).
  assert (Left : ivals_disjoint [(0,p)] [(8,q)] = free).
  { unfold ivals_disjoint. cbn [List.length Nat.add ivals_disjoint_fuel].
    rewrite Small, After. now destruct free. }
  assert (Right : ivals_disjoint [(8,q)] [(0,p)] = free).
  { unfold ivals_disjoint. cbn [List.length Nat.add ivals_disjoint_fuel].
    rewrite Small, After. now destruct free. }
  destruct first.
  - change (match (if ivals_disjoint [(8,q)] [(0,p)] then Some HR10 else Some HR11) with
    | Some r => zmap_add_nat 2 r home_pointer
    | None => home_pointer
    end = assigned Base free).
    rewrite Right. now destruct free.
  - set (initial := zmap_add_nat 2 HR10 (ZMap.empty hreg)).
    change (match (if ivals_disjoint [(0,p)] [(8,q)] then Some HR10 else Some HR11) with
    | Some r => zmap_add_nat 0 r initial
    | None => initial
    end = assigned Derived free).
    rewrite Left. now destruct free.
Qed.

Lemma combined_intervals count :
  exists seg,
    intervals_of keep_pointer (combined_blocks count) =
      (zmap_add_nat 0 [seg] (ZMap.empty (list ival)), [], ZMap.empty bool).
Proof.
  unfold intervals_of. cbn [combined_blocks build_intervals_blocks rb_insts].
  cbn [combined_requests scan_rinsts_points use_pointer use_pair ri_call].
  match goal with
  | |- context[scan_rinsts_points _ ?pt _ ?lh _] =>
    assert (One : single_interval lh) by (exists (0,5); reflexivity);
    destruct (scanned_intervals count pt lh One) as (stop & ends & Scan & seg & Tree)
  end.
  rewrite Scan. destruct ends as [tree bst]. cbn [ZMap.this] in Tree. subst tree.
  exists seg. reflexivity.
Qed.
