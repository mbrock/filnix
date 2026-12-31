(** We count the lines in each assembly sequence at a pair
    of ordered positions. The first sequence ends before the
    next one begins. This also applies when the two sequences
    have identical contents.

    The register emitter uses the last index of each selected
    instruction and may omit a jump between consecutive
    blocks. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Abi Layout EmitInst Emit Regs Amd64Survives Amd64SelectedAccess
  Amd64StaticUsesIndex Amd64StaticUsesSelect Amd64StaticUsesLines
  Amd64StaticUsesMap Amd64StaticUsesOrder.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The register emitter

    Its branch selector sees the next block when choosing
    the jump at the end of the current block. The prefix
    includes all the lines of the current block even when
    that jump falls through. *)

Local Lemma selected_blocks rc blocks ordinal eb next :
  nth_error blocks ordinal = Some eb -> ordinal < next ->
  length (preceding_blocks rc ordinal blocks) +
    S (length (flat_map (reinst_lines rc (eb_label eb)) (eb_insts eb)))
    <= length (preceding_blocks rc next blocks).
Proof.
  revert blocks next. induction ordinal as [|j IH]; intros [|b rest] [|next] At Lt;
    try discriminate; try lia.
  - injection At as ->. cbn [preceding_blocks]. unfold emitted_block.
    rewrite Amd64Survives.instruction_lines. cbn [length rev app]. rewrite !length_app. lia.
  - specialize (IH rest next At ltac:(lia)). cbn [preceding_blocks]. rewrite !length_app. lia.
Qed.

Local Lemma allocated_disjoint f pl rc ordinal pb j ei next other j' :
  let eb := build_eblock (plan_reads pl) pb in
  let eb' := build_eblock (plan_reads pl) other in
  nth_error (pl_blocks pl) ordinal = Some pb ->
  nth_error (pl_blocks pl) next = Some other ->
  nth_error (eb_insts eb) (length (before_index (Z.of_nat j) (eb_insts eb))) = Some ei ->
  ordinal < next \/ ordinal = next /\ j < j' ->
  length (allocated_prefix_at f pl rc ordinal eb j) +
    length (reinst_lines rc (eb_label eb) ei)
    <= length (allocated_prefix_at f pl rc next eb' j').
Proof.
  intros eb eb' Block Other At Order.
  unfold allocated_prefix_at. rewrite !length_app. cbn [length].
  destruct Order as [Earlier|[<- Earlier]].
  - pose proof (search_length (reinst_lines rc (eb_label eb)) _ _ _ At) as Bound.
    pose proof (selected_blocks rc _ _ _ _ (allocated_at_ordinal _ _ _ Block) Earlier)
      as Blocks.
    fold eb in Blocks. lia.
  - rewrite Block in Other. injection Other as <-. unfold eb'. fold eb.
    pose proof (search_order (reinst_lines rc (eb_label eb)) _ (Z.of_nat j) (Z.of_nat j')
      _ (selected_order (plan_reads pl) pb) ltac:(lia) At) as Inside.
    fold eb in Inside. lia.
Qed.

(** ## Two lookups in the same function

    Locations and checks disappear from the plan as
    separate instructions. A raw access always counts
    towards the next plan index. That is enough to order
    its lines before those of a later lookup. *)

Theorem locations_disjoint sy f pl ordinal b k raw rest q x off need pc lines
    next k' pc' lines' :
  nth_error (fn_blocks f) ordinal = Some b ->
  skipn k (b_insts b) = raw :: rest ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  located_lines sy f pl ordinal k = Some (pc,lines) ->
  located_lines sy f pl next k' = Some (pc',lines') ->
  ordinal < next \/ ordinal = next /\ k < k' ->
  pc + length lines <= pc'.
Proof.
  intros Block Here Raw First Second Order.
  unfold located_lines in First,Second. rewrite Block in First.
  destruct (nth_error (pl_blocks pl) ordinal) as [pb|] eqn:Plan; [|discriminate].
  destruct (nth_error (fn_blocks f) next) as [b'|] eqn:Other; [|discriminate].
  destruct (nth_error (pl_blocks pl) next) as [pb'|] eqn:Plan'; [|discriminate].
  set (j := plan_index (b_insts b) k) in First.
  set (j' := plan_index (b_insts b') k') in Second.
  assert (Earlier : ordinal < next \/ ordinal = next /\ j < j').
  { destruct Order as [Earlier|[<- Earlier]]; [now left|].
    rewrite Block in Other. injection Other as <-.
    right. split; [reflexivity|]. exact (plan_index_increases _ _ _ _ _ _ _ _ _ Here Raw Earlier). }
  destruct (allocated_context sy f pl) as [rc|]; [|discriminate].
  cbn zeta in First,Second.
  destruct (nth_error _ _) as [ei|] eqn:Inst in First; [|discriminate].
  destruct (nth_error _ _) in Second; [|discriminate].
  injection First as <- <-. injection Second as <- <-.
  exact (allocated_disjoint _ _ _ _ _ _ _ _ _ _ Plan Plan' Inst Earlier).
Qed.
