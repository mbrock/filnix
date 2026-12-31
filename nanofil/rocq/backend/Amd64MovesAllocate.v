(** The pointer has a higher priority than the word it
    addresses. Both values participate in every move,
    but the check also reads the pointer. The two live
    intervals overlap at the first store, so the allocator
    assigns distinct registers. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Order Plan Fuse FrameSlots Abi Asm Layout Regs RegsProof
  Amd64Survives Amd64AllocatedChoice Amd64Patch Amd64PatchPlan
  Amd64PatchBlocks Amd64PatchLive Amd64WordMoves Amd64MovesFuse Amd64MovesPlan
  Amd64MovesBlocks Amd64MovesLive.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition move_weights ms :=
  let rbs := move_rblocks ms in
  compute_temp_weights rbs (build_block_weights rbs (collect_backedges rbs) (ZMap.empty Z))
    (ZMap.empty Z).

Definition ranked (wm : ZMap.t Z) :=
  exists p y, 0 < y < p /\ ZMap.find 0 wm = Some p /\ ZMap.find 2 wm = Some y.

Lemma moves_ranked ms wm :
  ranked wm -> ranked (add_weights_rinsts (map move_operand ms) 1 wm).
Proof.
  revert wm. induction ms as [|[[] z] ms IH]; intros wm Weight; [exact Weight| |].
  all: cbn [map add_weights_rinsts move_operand direction read_value write_value
            ri_uses ri_defs add_weights_list];
       apply IH; destruct Weight as (p & y & Order & P0 & Y); exists (p + 1),(y + 1);
       unfold add_weight, zmap_find_nat, zmap_add_nat;
       change (Z.of_nat O) with 0; change (Z.of_nat 2) with 2.
  all: repeat first [rewrite ZF.add_eq_o by reflexivity|rewrite ZF.add_neq_o by discriminate].
  all: rewrite P0, Y; split; [lia|now split].
Qed.

Lemma moves_priority s d ms : ranked (move_weights (moves s d ms)).
Proof.
  set (initial := add_weights_rinsts [use_pointer;read_value;write_value] 1 (ZMap.empty Z)).
  change (ranked (add_weights_rinsts (map move_operand ms) 1 initial)).
  apply moves_ranked. exists 3,2. split; [lia|now split].
Qed.

Lemma ranked_candidates k weights :
  eligible_class k = true -> ranked weights ->
  take_candidates_acc candidate_cap
    (msort weighted_tid_cmp
      (collect_eligible_weighted [(0,P);(1,A);(2,k)] None weights []))
    (ZMap.empty unit) [] =
      (zmap_add_nat 2 tt (zmap_add_nat 0 tt (ZMap.empty unit)),[O;2%nat]).
Proof.
  intros Eligible (p & y & Order & P0 & Y).
  cbn [collect_eligible_weighted eligible_class negb andb].
  rewrite P0, (proj2 (Z.gtb_lt p 0) ltac:(lia)).
  cbn [collect_eligible_weighted eligible_class negb andb].
  rewrite Eligible. cbn [andb]. rewrite Y, (proj2 (Z.gtb_lt y 0) ltac:(lia)).
  unfold msort. cbn [fold_left push_run merge_runs merge merge_steps List.length Nat.add
                     weighted_tid_cmp fst].
  assert (OrderWeights : weighted_tid_cmp (y,Z.to_nat 2) (p,Z.to_nat 0) = Datatypes.Gt).
  { unfold weighted_tid_cmp. cbn [fst].
    rewrite (proj2 (Z.compare_gt_iff p y) ltac:(lia)). reflexivity. }
  now rewrite OrderWeights.
Qed.

Lemma move_candidates s d ms :
  take_candidates_acc candidate_cap
    (msort weighted_tid_cmp
      (collect_eligible_weighted (ZMap.elements move_cm) None (move_weights (moves s d ms)) []))
    (ZMap.empty unit) [] =
      (zmap_add_nat 2 tt (zmap_add_nat 0 tt (ZMap.empty unit)),[O;2%nat]).
Proof. exact (ranked_candidates L _ eq_refl (moves_priority s d ms)). Qed.

(** ## The common point

    The scan assigns four positions to each instruction.
    It reads both values at position nine. Later moves
    can extend either interval, but neither can lose
    that point. *)

Local Open Scope nat_scope.

Definition at_point n (iv : ival) := fst iv <= n <= snd iv.

Definition together n (lh : ZMap.t ival) :=
  exists p y, at_point n p /\ at_point n y /\
  ZMap.this lh =
    ZMap.this (zmap_add_nat 2 y (zmap_add_nat 0 p (ZMap.empty ival))).

Lemma extend_point n pt lo hi :
  at_point n (lo,hi) -> at_point n (nat_min lo pt,nat_max hi pt).
Proof.
  unfold at_point, nat_min, nat_max. cbn [fst snd]. intro Old.
  destruct (nat_ltb lo pt) eqn:L, (nat_ltb hi pt) eqn:H;
    rewrite ?nat_ltb_spec, ?nat_ltb_false_spec in *; lia.
Qed.

Lemma extend_pointer n pt lh :
  together n lh -> together n (touch_lo_hi pt 0 lh).
Proof.
  intros ([lo hi] & y & P0 & Y & Same). destruct lh as [tree bst].
  cbn [ZMap.this] in Same. subst tree.
  exists (nat_min lo pt,nat_max hi pt),y.
  split; [now apply extend_point|now split].
Qed.

Lemma extend_value n pt lh :
  together n lh -> together n (touch_lo_hi pt 2 lh).
Proof.
  intros (p & [lo hi] & P0 & Y & Same). destruct lh as [tree bst].
  cbn [ZMap.this] in Same. subst tree.
  exists p,(nat_min lo pt,nat_max hi pt).
  split; [exact P0|]. split; [now apply extend_point|reflexivity].
Qed.

Lemma later_moves ms pt lh :
  together 9 lh ->
  exists stop ends,
    scan_rinsts_points keep_moves pt (map move_operand ms) lh [] =
      (stop,ends,[]) /\ together 9 ends.
Proof.
  revert pt lh. induction ms as [|[[] z] ms IH]; intros pt lh Overlap.
  - exists pt,lh. now split.
  - exact (IH (S (S (S (S pt)))) _
      (extend_value 9 (S (S (S pt))) _ (extend_pointer 9 pt _ Overlap))).
  - exact (IH (S (S (S (S pt)))) _
      (extend_pointer 9 pt _ (extend_value 9 pt _ Overlap))).
Qed.

Definition move_intervals ms :=
  let rbs := move_rblocks ms in
  build_intervals_blocks keep_moves (build_rb_map rbs (ZMap.empty rblock))
    pointer_in pointer_out [0] true 0 rbs (ZMap.empty (list ival)) [] (ZMap.empty bool).

Definition both_intervals (p y : ival) :=
  zmap_add_nat 2 [y] (zmap_add_nat 0 [p] (ZMap.empty (list ival))).

Lemma move_overlap s d ms :
  exists p y, at_point 9 p /\ at_point 9 y /\
    move_intervals (moves s d ms) = (both_intervals p y,[],ZMap.empty bool).
Proof.
  unfold move_intervals. cbn [move_rblocks build_intervals_blocks rb_insts].
  cbn [move_operands moves map scan_rinsts_points use_pointer move_operand direction
       read_value write_value ri_call].
  match goal with
  | |- context[scan_rinsts_points _ ?pt _ ?lh _] =>
    assert (Overlap : together 9 lh) by
      (exists (0,9),(8,9); unfold at_point; cbn [fst snd]; repeat split; try lia; reflexivity);
    destruct (later_moves ms pt lh Overlap) as (stop & ends & Scan & p & y & P0 & Y & Tree)
  end.
  rewrite Scan. destruct ends as [tree bst]. cbn [ZMap.this] in Tree. subst tree.
  exists p,y. split; [exact P0|]. split; [exact Y|]. now destruct p, y.
Qed.

(** ## The chosen registers

    The allocator tries R10 first. It assigns that register
    to the pointer, then finds that R11 is the first free
    register for the value. The allocation validator accepts
    these choices on the original numbered block. *)

Lemma move_color n p y :
  at_point n p -> at_point n y ->
  color_candidates [0;2] (both_intervals p y)
    [] (ZMap.empty bool) (ZMap.empty (list nat)) init_reg_slots (ZMap.empty hreg) =
      move_homes.
Proof.
  destruct p as [a b], y as [u v]. unfold at_point. cbn [fst snd]. intros P0 Y.
  assert (Conflict : ivals_disjoint [(u,v)] [(a,b)] = false).
  { unfold ivals_disjoint. cbn [List.length Nat.add ivals_disjoint_fuel].
    rewrite (proj2 (nat_ltb_false_spec v a) ltac:(lia)),
      (proj2 (nat_ltb_false_spec b u) ltac:(lia)). reflexivity. }
  change (match (if ivals_disjoint [(u,v)] [(a,b)] then Some HR10 else Some HR11) with
    | Some r => zmap_add_nat 2 r home_pointer
    | None => home_pointer
    end = move_homes).
  now rewrite Conflict.
Qed.

Theorem moves_allocate s d ms :
  allocate_regs move_cm None [0] (move_rblocks (moves s d ms)) = Some move_homes.
Proof.
  unfold allocate_regs. fold (move_weights (moves s d ms)). rewrite move_candidates.
  fold keep_moves. rewrite move_liveness.
  change (nset_of_list (filter_keep_acc keep_moves [0] [])) with [0].
  fold (move_intervals (moves s d ms)).
  destruct (move_overlap s d ms) as (p & y & P0 & Y & Points). rewrite Points.
  change (collect_phi_partners (move_rblocks (moves s d ms)) (ZMap.empty (list nat))) with
    (ZMap.empty (list nat)).
  rewrite (move_color 9 p y P0 Y), moves_alloc_valid. reflexivity.
Qed.

Theorem moves_accepted n s d ms :
  accepted_map (move_function n s d ms) (move_plan n (moves s d ms)) move_tm move_cm move_homes.
Proof.
  unfold accepted_map, function_registers. rewrite Amd64MovesValid.move_no_setjmp. rewrite move_selected, move_params, move_numbered.
  split; [apply moves_allocate|apply moves_alloc_valid].
Qed.
