(** We follow the allocator's scan of the loop.
    Extra stores can extend the life of either
    address. The loaded word stays live through
    the last store. Its register is free when
    the subtraction produces the new count. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Order Regs RegsProof Amd64PatchBlocks Amd64PatchLive
  Amd64WordMoves Amd64MovesBlocks Amd64CopyBlocks Amd64CopyRegisters Amd64CopyIntervals
  Amd64Overlay Amd64RelayReads Amd64RelayBlocks Amd64RelayWeights Amd64RelayRegisters.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Local Open Scope nat_scope.

Definition relay_window p y a :=
  zmap_add_nat 5 (13,a) (zmap_add_nat 4 (9,y)
    (zmap_add_nat 2 (5,5) (zmap_add_nat 0 (5,p) (ZMap.empty ival)))).

Definition before_decrement pt (lh : ZMap.t ival) :=
  exists p y a, 13 < pt /\ p < pt /\ 13 <= y < pt /\ 13 <= a < pt /\
    ZMap.this lh = ZMap.this (relay_window p y a).

Lemma relay_store_window pt lh to :
  before_decrement pt lh ->
  before_decrement (4+pt)
    (touch_lo_hi pt (match to with Base => 0 | Derived => 5 end) (touch_lo_hi pt 4 lh)).
Proof.
  intros (p & y & a & Lower & P0 & End & Sum & Shape).
  destruct lh as [tree bst]. cbn [ZMap.this] in Shape. subst tree.
  destruct to.
  - exists pt,pt,a. repeat split; try lia.
    unfold touch_lo_hi.
    change (zmap_find_nat 4 _) with (Some (9,y)). cbn beta iota.
    rewrite (forward_touch 9 y pt ltac:(lia) ltac:(lia)).
    change (zmap_find_nat 0 _) with (Some (5,p)). cbn beta iota.
    rewrite (forward_touch 5 p pt ltac:(lia) P0). reflexivity.
  - exists p,pt,pt. repeat split; try lia.
    unfold touch_lo_hi.
    change (zmap_find_nat 4 _) with (Some (9,y)). cbn beta iota.
    rewrite (forward_touch 9 y pt ltac:(lia) ltac:(lia)).
    change (zmap_find_nat 5 _) with (Some (13,a)). cbn beta iota.
    rewrite (forward_touch 13 a pt Lower ltac:(lia)). reflexivity.
Qed.

Definition relay_end pr pt lh :=
  scan_rinsts_points (relay_keep pr true) pt [relay_decrement] lh [].

Lemma scan_relay pr ws pt lh :
  before_decrement pt lh ->
  exists stop ends,
    scan_rinsts_points (relay_keep pr true) pt (map relay_operand ws ++ [relay_decrement]) lh [] =
      relay_end pr stop ends /\ before_decrement stop ends.
Proof.
  revert pt lh. induction ws as [|to ws IH]; intros pt lh Window.
  - exists pt,lh. now split.
  - pose proof (IH _ _ (relay_store_window _ _ to Window)) as Rest.
    destruct to, pr; exact Rest.
Qed.


Definition relay_intervals pr ws :=
  let rbs := relay_rblocks ws in
  build_intervals_blocks (relay_keep pr true) (build_rb_map rbs (ZMap.empty rblock))
    copy_in copy_across [0;1] true O rbs (ZMap.empty (list ival)) [] (ZMap.empty bool).

Definition finish_relay pt lh :=
  touch_lo_hi (7+pt) 0 (touch_lo_hi (5+pt) 7 (touch_lo_hi (4+pt) 7
    (touch_lo_hi (3+pt) 7 (touch_lo_hi pt 2 lh)))).

Definition register_ranges pt y a :=
  zmap_add_nat 7 [(3 + pt,5 + pt)]
    (zmap_add_nat 5 [(13,a)] (zmap_add_nat 4 [(9,y)] (zmap_add_nat 2 [(5,pt)]
      (zmap_add_nat 0 [(0,7 + pt)] entry_ranges)))).

Theorem relay_ranges_found pr ws :
  exists pt y a, 13 < pt /\ 13 <= y < pt /\ 13 <= a < pt /\
    relay_intervals pr ws = (register_ranges pt y a,[],copy_polls).
Proof.
  unfold relay_intervals.
  cbn [relay_rblocks build_intervals_blocks rb_insts relay_operands relay_operand
       scan_rinsts_points ri_call].
  match goal with
  | |- context[scan_rinsts_points _ ?pt _ ?lh _] =>
    assert (Start : before_decrement pt lh) by
      (exists 10,14,14; repeat split; try lia; destruct pr; reflexivity);
    destruct (scan_relay pr ws pt lh Start) as
      (stop & ends & Scan & p & y & a & Late & P0 & End & Sum & Shape)
  end.
  rewrite Scan.
  exists stop,y,a. split; [exact Late|]. split; [exact End|]. split; [exact Sum|].
  transitivity ((flush_block_lh (ZMap.elements (finish_relay stop ends)) entry_ranges,
    @nil nat,copy_polls)).
  { destruct pr; reflexivity. }

  destruct ends as [tree bst]. cbn [ZMap.this] in Shape. subst tree.
  unfold finish_relay, touch_lo_hi.
  change (zmap_find_nat 2 _) with (Some (5,5)). cbn beta iota.
  rewrite (forward_touch 5 5 stop ltac:(lia) ltac:(lia)).
  change (zmap_find_nat 7 (zmap_add_nat 2 _ _)) with (@None ival).
  cbn beta iota.
  change (zmap_find_nat 7 (zmap_add_nat 7 (3+stop,3+stop) _)) with (Some (3+stop,3+stop)).
  cbn beta iota.
  rewrite (forward_touch (3+stop) (3+stop) (4+stop) ltac:(lia) ltac:(lia)).
  change (zmap_find_nat 7 _) with (Some (3+stop,4+stop)). cbn beta iota.
  rewrite (forward_touch (3+stop) (4+stop) (5+stop) ltac:(lia) ltac:(lia)).
  change (zmap_find_nat 0 _) with (Some (5,p)). cbn beta iota.
  rewrite (forward_touch 5 p (7+stop) ltac:(lia) ltac:(lia)). reflexivity.
Qed.
