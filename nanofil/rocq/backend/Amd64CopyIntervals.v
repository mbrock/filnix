(** The allocator scans the body before assigning
    registers. We follow the three values that can
    be live at a move. The last use of the copied
    word always precedes the definition of the new
    counter. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Order Regs RegsProof Amd64PatchBlocks Amd64PatchLive
  Amd64WordMoves Amd64MovesBlocks Amd64CopyBlocks Amd64CopyRegisters.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Local Open Scope nat_scope.

Definition copy_window p y :=
  zmap_add_nat 4 (13,y) (zmap_add_nat 2 (5,5) (zmap_add_nat 0 (5,p) (ZMap.empty ival))).

Definition before_count pt (lh : ZMap.t ival) :=
  exists p y, 13 < pt /\ p < pt /\ y < pt /\
    ZMap.this lh = ZMap.this (copy_window p y).

Lemma forward_touch lo hi pt :
  lo < pt -> hi < pt -> (nat_min lo pt,nat_max hi pt) = (lo,pt).
Proof.
  intros L H. unfold nat_min, nat_max.
  now rewrite (proj2 (nat_ltb_spec lo pt) L), (proj2 (nat_ltb_spec hi pt) H).
Qed.

Lemma extend_window pt lh read_at :
  pt <= read_at -> read_at < S (S (S (S pt))) ->
  before_count pt lh ->
  before_count (S (S (S (S pt)))) (touch_lo_hi read_at 4 (touch_lo_hi pt 0 lh)).
Proof.
  intros Lo Hi (p & y & Lower & P0 & End & Shape).
  destruct lh as [tree bst]. cbn [ZMap.this] in Shape. subst tree.
  exists pt,read_at. repeat split; try lia.
  unfold touch_lo_hi.
  change (zmap_find_nat 0 _) with (Some (5,p)). cbn beta iota.
  rewrite (forward_touch 5 p pt ltac:(lia) P0).
  change (zmap_find_nat 4 _) with (Some (13,y)). cbn beta iota.
  rewrite (forward_touch 13 y read_at ltac:(lia) ltac:(lia)). reflexivity.
Qed.


Lemma store_window pt lh :
  before_count pt lh ->
  before_count (S (S (S (S pt)))) (touch_lo_hi pt 0 (touch_lo_hi pt 4 lh)).
Proof.
  intros (p & y & Lower & P0 & End & Shape).
  destruct lh as [tree bst]. cbn [ZMap.this] in Shape. subst tree.
  exists pt,pt. repeat split; try lia.
  unfold touch_lo_hi.
  change (zmap_find_nat 4 _) with (Some (13,y)). cbn beta iota.
  rewrite (forward_touch 13 y pt Lower End).
  change (zmap_find_nat 0 _) with (Some (5,p)). cbn beta iota.
  rewrite (forward_touch 5 p pt ltac:(lia) P0). reflexivity.
Qed.

Definition count_scan pt lh :=
  scan_rinsts_points (copy_keep true) pt [decrement] lh [].

Lemma scan_copy ms pt lh :
  before_count pt lh ->
  exists stop ends,
    scan_rinsts_points (copy_keep true) pt (map copy_operand ms ++ [decrement]) lh [] =
      count_scan stop ends /\ before_count stop ends.
Proof.
  revert pt lh. induction ms as [|[[] z] ms IH]; intros pt lh Window.
  - exists pt,lh. now split.
  - exact (IH _ _ (extend_window pt lh (S (S (S pt))) ltac:(lia) ltac:(lia) Window)).
  - exact (IH _ _ (store_window pt lh Window)).
Qed.

Definition copy_intervals ms :=
  let rbs := copy_rblocks ms in
  build_intervals_blocks (copy_keep true) (build_rb_map rbs (ZMap.empty rblock))
    copy_in copy_across [0;1] true O rbs (ZMap.empty (list ival)) [] (ZMap.empty bool).

Definition finish_ranges pt lh :=
  touch_lo_hi (7+pt) 0 (touch_lo_hi (5+pt) 5 (touch_lo_hi (4+pt) 5
    (touch_lo_hi (3+pt) 5 (touch_lo_hi pt 2 lh)))).

Definition entry_ranges :=
  zmap_add_nat 1 [(0,2)] (zmap_add_nat 0 [(0,4)] (ZMap.empty (list ival))).

Definition copy_ranges pt y :=
  zmap_add_nat 5 [(3 + pt,5 + pt)]
    (zmap_add_nat 4 [(13,y)] (zmap_add_nat 2 [(5,pt)]
      (zmap_add_nat 0 [(0,7 + pt)] entry_ranges))).

Definition copy_polls := zmap_add_nat 2 true (zmap_add_nat 0 true (ZMap.empty bool)).

Theorem ranges_found s d ms :
  exists pt y, 13 < pt /\ y < pt /\
    copy_intervals (moves s d ms) = (copy_ranges pt y,[],copy_polls).
Proof.
  unfold copy_intervals.
  cbn [copy_rblocks build_intervals_blocks rb_insts copy_operands moves map app
       scan_rinsts_points use_pointer copy_operand direction ri_call].
  match goal with
  | |- context[scan_rinsts_points _ ?pt _ ?lh _] =>
    assert (Start : before_count pt lh) by
      (exists 14,14; repeat split; try lia; reflexivity);
    destruct (scan_copy ms pt lh Start) as (stop & ends & Scan & p & y & Late & P0 & End & Shape)
  end.
  rewrite Scan.
  exists stop,y. split; [exact Late|]. split; [exact End|].
  change ((flush_block_lh (ZMap.elements (finish_ranges stop ends)) entry_ranges,
    @nil nat,copy_polls) = (copy_ranges stop y,[],copy_polls)).
  destruct ends as [tree bst]. cbn [ZMap.this] in Shape. subst tree.
  unfold finish_ranges, touch_lo_hi.
  change (zmap_find_nat 2 _) with (Some (5,5)). cbn beta iota.
  rewrite (forward_touch 5 5 stop ltac:(lia) ltac:(lia)).

  change (zmap_find_nat 5 (zmap_add_nat 2 _ _)) with (@None ival).
  cbn beta iota.
  change (zmap_find_nat 5 (zmap_add_nat 5 (3+stop,3+stop) _)) with (Some (3+stop,3+stop)).
  cbn beta iota.
  rewrite (forward_touch (3+stop) (3+stop) (4+stop) ltac:(lia) ltac:(lia)).
  change (zmap_find_nat 5 _) with (Some (3+stop,4+stop)). cbn beta iota.
  rewrite (forward_touch (3+stop) (4+stop) (5+stop) ltac:(lia) ltac:(lia)).
  change (zmap_find_nat 0 _) with (Some (5,p)). cbn beta iota.
  rewrite (forward_touch 5 p (7+stop) ltac:(lia) ltac:(lia)). reflexivity.
Qed.

(** ## Register selection

    The address overlaps the loop counter. The
    incoming count dies before the [[phi]] defines
    that counter. It can share the register that
    survives the poll. *)

Definition copy_partners := collect_phi_partners (copy_rblocks []) (ZMap.empty (list nat)).

Lemma copy_color pt y : y < pt ->
  color_candidates copy_order (copy_ranges pt y)
    [] copy_polls copy_partners init_reg_slots (ZMap.empty hreg) =
      copy_homes false.
Proof.
  intro End.
  assert (Reuse : ivals_disjoint [(3+pt,5+pt)] [(13,y)] = true).
  { unfold ivals_disjoint. cbn [List.length Nat.add ivals_disjoint_fuel].
    rewrite (proj2 (nat_ltb_spec y (S (S (S pt)))) ltac:(lia)).
    now destruct (nat_ltb (S (S (S (S (S pt))))) 13). }
  set (base := zmap_add_nat 4 HR10 (zmap_add_nat 0 HRbx (ZMap.empty hreg))).
  set (slots := update_reg_ivals HR10 [(13,y)]
    (update_reg_ivals HRbx [(0,7+pt)] init_reg_slots)).
  set (finish := color_candidates [2;1] (copy_ranges pt y) [] copy_polls copy_partners).
  change (match (if ivals_disjoint [(3+pt,5+pt)] [(13,y)] then Some HR10 else Some HR11) with
    | Some r => finish
        (update_reg_ivals r (ivals_union (lookup_reg_ivals r slots) [(3+pt,5+pt)]) slots)
        (zmap_add_nat 5 r base)
    | None => finish slots base
    end = copy_homes false).
  rewrite Reuse. destruct pt; reflexivity.
Qed.
