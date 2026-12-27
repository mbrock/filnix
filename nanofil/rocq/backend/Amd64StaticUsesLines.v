(** We compute the lines before an access in an emitted
    function. The prefix contains the prologue, all preceding
    blocks, the current block's label and the instructions
    before the access. Its length is the line index in the
    procedure model.

    The stack emitter places the plan's instructions in
    order. The register emitter first selects instructions
    and can omit a jump to the next block. We use that next
    block when computing the prefix, including the jump at
    the end of the last preceding block. *)

From Stdlib Require Import String List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg.
From Backend Require Import Text Asm Plan Abi Layout EmitInst Emit Regs
  Amd64Survives Amd64AllocatedChoice Amd64SelectedAccess
  Amd64StaticUsesIndex Amd64StaticUsesSelect.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The stack emitter

    Both emitters start with the function symbol. A stack
    function then enters its frame and emits its blocks
    directly from the plan. *)

Definition symbol_lines p cx :=
  let impl := impl_symbol (pl_sig p) (cx_name cx) in
  [Dir (DSection SText); p2align 4]
  ++ linkage_globl (pl_linkage p) impl
  ++ [Dir (DType (LSym impl) (LSym "function")); label impl].

Definition stack_prefix pl ordinal pb j :=
  let cx := plan_ctx pl in
  let lab := pb_label pb in
  symbol_lines pl cx ++ entry_lines cx pl ++
  flat_map (block_lines cx) (firstn ordinal (pl_blocks pl)) ++
  label (block_label cx lab) :: insts_lines cx lab 0 (firstn j (pb_insts pb)).

Local Lemma stack_before cx lab ins j pi i :
  nth_error ins j = Some pi ->
  exists post,
    insts_lines cx lab i ins =
      insts_lines cx lab i (firstn j ins) ++ inst_lines cx lab (i + Z.of_nat j) pi ++ post.
Proof.
  revert ins i. induction j as [|j IH]; intros [|x rest] i At; try discriminate At.
  - injection At as ->. cbn [firstn insts_lines app]. rewrite Z.add_0_r. eexists. reflexivity.
  - destruct (IH rest (i+1)%Z At) as (post & Later).
    exists post. cbn [firstn insts_lines]. rewrite Later, <- app_assoc.
    replace (i + Z.of_nat (S j))%Z with (i + 1 + Z.of_nat j)%Z by lia. reflexivity.
Qed.

Lemma stack_lines_at pl ordinal pb j pi :
  nth_error (pl_blocks pl) ordinal = Some pb ->
  nth_error (pb_insts pb) j = Some pi ->
  exists post,
    Emit.function_code false pl = stack_prefix pl ordinal pb j ++
      inst_lines (plan_ctx pl) (pb_label pb) (Z.of_nat j) pi ++ post.
Proof.
  intros Block Inst.
  destruct (stack_before (plan_ctx pl) (pb_label pb) _ _ _ 0%Z Inst) as (after & Body).
  rewrite Z.add_0_l in Body.
  assert (Blocks : pl_blocks pl = firstn ordinal (pl_blocks pl) ++
      pb :: skipn (S ordinal) (pl_blocks pl)).
  { rewrite <- (firstn_skipn ordinal (pl_blocks pl)) at 1.
    f_equal. clear Inst Body. revert Block.
    generalize (pl_blocks pl). induction ordinal as [|k IH]; intros [|b rest] At; try discriminate.
    - injection At as ->. reflexivity.
    - exact (IH rest At). }
  unfold Emit.function_code, stack_prefix, symbol_lines. cbn zeta.
  unfold blocks_lines. cbn beta iota.
  eexists. rewrite (f_equal (flat_map (block_lines (plan_ctx pl))) Blocks), flat_map_app.
  cbn [flat_map]. unfold block_lines. rewrite Body, <- !app_assoc. cbn [app].
  rewrite <- !app_assoc. reflexivity.
Qed.

(** ## The register emitter

    We recover the actual register assignment and frame
    choice from the allocation pass. A function with a
    private entry also puts a shim before the ordinary
    entry instructions. *)

Definition allocated_context sy f pl :=
  let '(tm,cm,names,_) := number_func_blocks (fn_blocks f)
    (number_params (body_params f) (nm_empty, ZMap.empty class, [], O)) in
  let ebs := allocated_blocks pl in
  let bm := number_eblocks_labels ebs O nm_empty in
  let params := names_to_tids tm (map snd (body_params f)) in
  let rbs := eblocks_to_r_acc tm bm O ebs [] in
  match allocate_regs cm (nm_find FrameSlots.va_snapshot tm) params rbs with
  | None => None
  | Some rm =>
      let built := build_rctx (entry_plan f pl) (rev' names) cm rm in
      let ctx framed := mkRCtx (rc_cx built) (rc_reg built) (rc_class built) (rc_saves built)
                               framed sy in
      Some (ctx (lines_reach_safepoint (reblocks_lines_acc (ctx true) ebs [])))
  end.

Definition allocated_head f pl rc :=
  let p := entry_plan f pl in
  let cx := rc_cx rc in
  symbol_lines p cx ++
  (if has_private_entry p
   then let '(ls, _, _) := typed_locations (pl_incoming p) (pl_return p) in
        private_shim_acc (pl_incoming p) ls [] ++ [label (private_label (cx_name cx))]
   else []) ++
  rentry_lines rc p.

Lemma allocated_body_at sy f pl code :
  function_code_allocated sy f pl = Some code ->
  exists rc post,
    allocated_context sy f pl = Some rc /\
    context_selection sy f pl rc /\
    code = allocated_head f pl rc ++ reblocks_lines_acc rc (allocated_blocks pl) [] ++ post.
Proof.
  unfold function_code_allocated, allocated_context, context_selection. cbn zeta.
  destruct (number_func_blocks _ _) as [[[tm cm] names] count].
  rewrite Amd64Survives.blocks_shared. fold (allocated_blocks pl).
  destruct (allocate_regs _ _ _ _) as [rm|] eqn:Allocated; [|discriminate].
  unfold entry_plan. cbn zeta.
  assert (Get : forall xs ys : list line, Some xs = Some ys -> xs = ys) by congruence.
  destruct (lines_reach_safepoint _) eqn:Frame; intros Code; apply Get in Code; subst code.
  all: eexists _, _; split; [reflexivity|].
  all: split; [exists rm; split; reflexivity|].
  all: unfold allocated_head, symbol_lines, entry_plan; cbv beta iota zeta;
       rewrite <- !app_assoc; reflexivity.
Qed.

(** ## Fallthrough and the current block

    To measure an earlier block we pass the entire remaining
    list to its jump selector. The last jump before the chosen
    block can then fall through to the label at its start. *)

Definition emitted_block rc eb rest :=
  let next := match rest with eb' :: _ => Some (eb_label eb') | [] => None end in
  label (block_label (rc_cx rc) (eb_label eb))
  :: reinsts_lines_acc rc (eb_label eb) (eb_insts eb) []
  ++ rejump_lines rc (eb_label eb) next (eb_jump eb).

Fixpoint preceding_blocks rc ordinal ebs :=
  match ordinal, ebs with
  | S k, eb :: rest => emitted_block rc eb rest ++ preceding_blocks rc k rest
  | _, _ => []
  end.

Local Lemma allocated_before rc ordinal ebs acc eb :
  nth_error ebs ordinal = Some eb ->
  exists post,
    reblocks_lines_acc rc ebs acc =
    rev acc ++ preceding_blocks rc ordinal ebs ++
      label (block_label (rc_cx rc) (eb_label eb))
      :: flat_map (reinst_lines rc (eb_label eb)) (eb_insts eb) ++ post.
Proof.
  revert ebs acc. induction ordinal as [|k IH]; intros [|b rest] acc At; try discriminate At.
  - injection At as ->. cbn [reblocks_lines_acc preceding_blocks].
    destruct (Amd64Survives.block_prefix rc rest
      (rev_append (emitted_block rc eb rest) acc)) as (post & End).
    unfold emitted_block in End. rewrite End, rev_append_rev, rev_app_distr, rev_involutive.
    rewrite Amd64Survives.instruction_lines, <- !app_assoc. cbn [rev app].
    rewrite <- app_assoc. eexists. reflexivity.
  - destruct (IH rest (rev_append (emitted_block rc b rest) acc) At) as (post & Later).
    exists post. cbn [reblocks_lines_acc preceding_blocks].
    rewrite rev_append_rev, rev_app_distr, rev_involutive, <- !app_assoc in Later.
    rewrite rev_append_rev, <- app_assoc. exact Later.
Qed.

Definition allocated_prefix_at f pl rc ordinal eb j :=
  allocated_head f pl rc ++ preceding_blocks rc ordinal (allocated_blocks pl) ++
  label (block_label (rc_cx rc) (eb_label eb))
  :: flat_map (reinst_lines rc (eb_label eb)) (before_index (Z.of_nat j) (eb_insts eb)).

Theorem allocated_lines_at sy f pl code ordinal pb j fi :
  let eb := build_eblock (plan_reads pl) pb in
  lower_function sy f = Some pl -> function_code_allocated sy f pl = Some code ->
  nth_error (pl_blocks pl) ordinal = Some pb ->
  access_instruction fi -> nth_error (pb_insts pb) j = Some (PInst fi) ->
  exists rc ei post,
    allocated_context sy f pl = Some rc /\ accepted_homes f pl rc /\
    eb_label eb = pb_label pb /\ last_index ei = Z.of_nat j /\
    chosen_access (plan_reads pl) (pb_insts pb) fi ei /\
    nth_error (eb_insts eb) (length (before_index (Z.of_nat j) (eb_insts eb))) = Some ei /\
    code = allocated_prefix_at f pl rc ordinal eb j ++
      reinst_lines rc (eb_label eb) ei ++ post.
Proof.
  intros eb Lower Emit Block Access Inst.
  destruct (allocated_body_at _ _ _ _ Emit) as (rc & tail & Built & Choice & Code).
  destruct (selected_position (plan_reads pl) _ _ _ Access Inst)
    as (Label & ei & after & Id & Pick & Split).
  fold eb in Label, Split.
  pose proof (allocated_at_ordinal _ _ _ Block) as At. fold eb in At.
  destruct (allocated_before rc _ _ [] _ At) as (endlines & Body).
  set (before := before_index (Z.of_nat j) (eb_insts eb)).
  fold before in Split. rewrite Split, flat_map_app in Body. cbn [flat_map rev app] in Body.
  exists rc,ei.
  eexists. split; [exact Built|]. split; [exact (selected_homes _ _ _ _ Lower Choice)|].
  split; [exact Label|]. split; [exact Id|]. split; [exact Pick|]. split.
  - fold before. rewrite Split, nth_error_app2 by lia. now rewrite Nat.sub_diag.
  - unfold allocated_prefix_at. fold before.
    rewrite Code, Body, <- !app_assoc. cbn [app]. rewrite <- !app_assoc. reflexivity.
Qed.
