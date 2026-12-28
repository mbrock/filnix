(** A machine jump counts lines from the start of the assembly file.
    The IR instead names a block and the instructions still to execute.
    We count the preceding module pieces, the prologue and the blocks
    that the register allocator emitted before the current instruction. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Plan Fuse Abi Layout Emit Regs Located
  Amd64Labels Amd64Flow Amd64ProcedureLoop Amd64LoopGuard Amd64Compiled
  Amd64AuditCompiler Amd64Survives Amd64StaticUsesLines
  Amd64EmitSafety Amd64EmitListing.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** A function may follow data or other functions. We count their lines
    after flattening both levels of the compiler's output. *)
Definition head outputs index f pl rc :=
  output_lines (firstn index outputs) ++ allocated_head f pl rc.

Definition listing outputs index f pl rc := exists tail,
  output_lines outputs = head outputs index f pl rc ++
    reblocks_lines_acc rc (allocated_blocks pl) [] ++ tail.

Theorem emitted_listing md outputs index f :
  force_pieces (module_code_allocated md) = Some outputs ->
  nth_error md index = Some (IFunc f) -> setjmp_func f = false ->
  exists pl rc, lower_function (module_symbols md) f = Some pl /\
    allocated_context (module_symbols md) f pl = Some rc /\ listing outputs index f pl rc.
Proof.
  intros Built At Plain.
  destruct (function_piece _ _ _ _ Built At Plain) as (pl & ls & Lower & Emit & Piece).
  destruct (allocated_body_at _ _ _ _ Emit) as (rc & tail & Context & _ & Lines).
  exists pl, rc. split; [exact Lower|]. split; [exact Context|].
  destruct (nth_error_split _ _ Piece) as (pre & post & -> & Len).
  exists (tail ++ output_lines post). unfold head, output_lines.
  rewrite <- Len, firstn_app, firstn_all, Nat.sub_diag. cbn [firstn].
  rewrite app_nil_r, !concat_app. cbn [List.concat].
  rewrite Lines, !concat_app. cbn [List.concat]. now rewrite app_nil_r, <- !app_assoc.
Qed.

(** The last jump of an earlier block can disappear when its destination
    comes next. We give [preceding_blocks] the whole list for that reason. *)
Lemma body_split rc n blocks eb : nth_error blocks n = Some eb ->
  reblocks_lines_acc rc blocks [] = preceding_blocks rc n blocks ++
    emitted_block rc eb (skipn (S n) blocks) ++ reblocks_lines_acc rc (skipn (S n) blocks) [].
Proof.
  revert blocks. induction n as [|n IH]; intros [|b bs] At; try discriminate.
  - injection At as <-. apply emitted_cons.
  - rewrite emitted_cons, (IH bs At). cbn [preceding_blocks skipn]. now rewrite app_assoc.
Qed.

(** ## Matching the two instruction lists

    A source location emits nothing. A [[check]] and its adjacent access
    share a single start, so the second instruction has no independent
    cut. We check the grouping against both lists before counting lines. *)

Record group := Group { source : list inst; chosen : list einst }.

Inductive direct : group -> Prop :=
| dropped file pos : direct (Group [Loc file pos] [])
| single i idx fi : fused_inst (prepared_check i) [] = Some (fi,false) ->
    direct (Group [i] [EPlain idx (PInst fi)])
| pair i j idx fi : fused_inst (prepared_check i) [prepared_check j] = Some (fi,true) ->
    direct (Group [i;j] [EPlain idx (PInst fi)]).

Definition aligned pl b eb gs :=
  b_label b = eb_label eb /\ b_phis b = eb_phis eb /\
  b_insts b = flat_map source gs /\ eb_insts eb = flat_map chosen gs /\
  eb_jump eb = EJumpPlain (lower_jump (pl_ret pl) (pl_return pl) (b_jump b)) /\
  Forall direct gs.

Definition direct_function f pl := Forall2 (fun b eb => exists gs, aligned pl b eb gs)
  (fn_blocks f) (allocated_blocks pl).

Lemma block_groups f pl n b : direct_function f pl -> nth_error (fn_blocks f) n = Some b ->
  exists eb gs, nth_error (allocated_blocks pl) n = Some eb /\ aligned pl b eb gs.
Proof.
  intro P. revert n. induction P as [|x y xs ys [gs Match] Rest IH]; intros [|n] At;
    try discriminate.
  - injection At as <-. exists y, gs. now split.
  - exact (IH n At).
Qed.

Section Positions.
Context (outputs : list (list (list line))) (index : nat) (f : func) (pl : plan) (rc : rctx).

Definition before_block n := head outputs index f pl rc ++ preceding_blocks rc n (allocated_blocks pl).
Definition target_name b := block_label (rc_cx rc) (b_label b).
Definition group_lines b gs := flat_map (reinst_lines rc (b_label b)) (flat_map chosen gs).
Definition jump_lines n b := rejump_lines rc (b_label b)
  (option_map eb_label (hd_error (skipn (S n) (allocated_blocks pl))))
  (EJumpPlain (lower_jump (pl_ret pl) (pl_return pl) (b_jump b))).

(** The label occupies its own line. A jump lands just past it, at
    the same address as the first instruction after the [[phi]] moves
    on the incoming edge. The empty suffix names the terminator. *)
Inductive position : point -> nat -> list line -> Prop :=
| entering n b from : nth_error (fn_blocks f) n = Some b ->
    position (Enter (b_label b) from) (S (List.length (before_block n))) []
| executing n b eb pre rest : nth_error (fn_blocks f) n = Some b ->
    nth_error (allocated_blocks pl) n = Some eb -> aligned pl b eb (pre ++ rest) ->
    position (Exec (b_label b) (flat_map source rest) (b_jump b))
      (List.length (before_block n ++ label (target_name b) :: group_lines b pre))
      (match rest with [] => jump_lines n b | g :: _ => group_lines b [g] end).

Definition located_at l pc := lf_fn (lc_frame l) = f /\
  exists lines, position (lf_at (lc_frame l)) pc lines.

Hypothesis Listing : listing outputs index f pl rc.
Hypothesis Direct : direct_function f pl.

Lemma block_lines_at n b eb gs : nth_error (allocated_blocks pl) n = Some eb ->
  aligned pl b eb gs -> exists tail, output_lines outputs = before_block n ++
    label (target_name b) :: group_lines b gs ++ jump_lines n b ++ tail.
Proof.
  intros At (Name & _ & _ & Body & Jump & _). destruct Listing as [tail File].
  exists (reblocks_lines_acc rc (skipn (S n) (allocated_blocks pl)) [] ++ tail).
  unfold before_block, target_name, group_lines, jump_lines.
  rewrite File, (body_split _ _ _ _ At), block_contents, <- Name, Body, Jump, <- !app_assoc.
  cbn [app]. now rewrite <- !app_assoc.
Qed.

Lemma group_append b xs ys : group_lines b (xs ++ ys) = group_lines b xs ++ group_lines b ys.
Proof. unfold group_lines. now rewrite !flat_map_app. Qed.

Theorem position_lines pt pc lines : position pt pc lines -> placed_at (output_lines outputs) pc lines.
Proof.
  intros [n b from At|n b eb pre rest At Here Match].
  - intros [|k] l Bad; discriminate.
  - destruct (block_lines_at _ _ _ _ Here Match) as [tail File].
    rewrite File, group_append, <- app_assoc.
    set (prefix := before_block n ++ label (target_name b) :: group_lines b pre).
    replace (before_block n ++ label (target_name b) :: group_lines b pre ++
      group_lines b rest ++ jump_lines n b ++ tail) with
      (prefix ++ group_lines b rest ++ jump_lines n b ++ tail)
      by (unfold prefix; rewrite <- app_assoc; reflexivity).
    destruct rest as [|g rest].
    + apply (placed_in_piece prefix (jump_lines n b) tail).
    + change (g :: rest) with ([g] ++ rest). rewrite group_append, <- app_assoc.
      apply placed_in_piece.
Qed.

Theorem resolve_block n b from pc : unique_labels (output_lines outputs) = true ->
  nth_error (fn_blocks f) n = Some b ->
  let dst := S (List.length (before_block n)) in
  label_pc (output_lines outputs) (target_name b) = Some dst /\
  next_pc (output_lines outputs) pc (Some (target_name b)) = Some dst /\
  position (Enter (b_label b) from) dst [].
Proof.
  intros Unique At dst. destruct (block_groups _ _ _ _ Direct At) as (eb & gs & Here & Match).
  destruct (block_lines_at _ _ _ _ Here Match) as [tail File].
  assert (Lookup : label_pc (output_lines outputs) (target_name b) = Some dst).
  { exact (label_pc_at _ _ _ _ Unique File). }
  split; [exact Lookup|]. split; [exact Lookup|now constructor].
Qed.

Lemma first_group n b : nth_error (fn_blocks f) n = Some b ->
  exists lines, position (Exec (b_label b) (b_insts b) (b_jump b))
    (S (List.length (before_block n))) lines.
Proof.
  intro At. destruct (block_groups _ _ _ _ Direct At) as (eb & gs & Here & Match).
  pose proof (executing n b eb [] gs At Here Match) as Start.
  rewrite length_app in Start. cbn [List.length group_lines flat_map] in Start.
  rewrite Nat.add_1_r in Start. rewrite (proj1 (proj2 (proj2 Match))). eexists. exact Start.
Qed.

Theorem prologue_end b bs : fn_blocks f = b :: bs ->
  let pre := head outputs index f pl rc in
  nth_error (output_lines outputs) (List.length pre) = Some (label (target_name b)) /\
  position (Enter (b_label b) None) (S (List.length pre)) [].
Proof.
  intros Blocks pre. assert (At : nth_error (fn_blocks f) 0 = Some b) by now rewrite Blocks.
  destruct (block_groups _ _ _ _ Direct At) as (eb & gs & Here & Match).
  destruct (block_lines_at _ _ _ _ Here Match) as [tail File].
  assert (First : before_block 0 = pre) by (unfold before_block; cbn [preceding_blocks]; apply app_nil_r).
  rewrite <- First. split; [|now constructor]. rewrite File, nth_error_app2 by lia.
  now rewrite Nat.sub_diag.
Qed.
End Positions.
