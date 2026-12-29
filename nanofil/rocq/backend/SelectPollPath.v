(** A [[poll]] sits between the jump to a block and the block's
    first instruction. Source locations on either side of the jump
    emit no code. They leave the store and all pointer demands intact. *)

From Stdlib Require Import List Relations ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Located LocatedAllocation LocatedNeed Gimso SelectRep SelectCopy SelectJump
  SelectDriver SelectLiveness SelectRetained SelectRuntime SelectWindows Amd64Machine Amd64Word Fuse.
Import ListNotations.
Local Open Scope Z_scope.

Lemma locations ge lo f st locals cs b locs rest j m fuel : prepared_insts locs = [] ->
  local_path ge lo [] (at_inst f st locals cs b (locs ++ rest) j m fuel)
    (at_inst f st locals cs b rest j m fuel).
Proof.
  induction locs as [|i locs IH]; intro Empty; [apply rt_refl|]. destruct i; try discriminate.
  eapply rt_trans; [|exact (IH Empty)]. apply rt_step. split; [|split; [reflexivity|split; [reflexivity|intros; contradiction]]].
  eapply lstep_local with (s0:=st) (s1:=st) (s2:=st)
    (c':=config_of lo (at_inst f st locals cs b (locs ++ rest) j m fuel));
    try apply loses_same; try reflexivity.
  - apply step_next. reflexivity.
  - split; [|intros; reflexivity]. intros n k Member [Bad|Bad]; [contradiction|exfalso; apply Bad; reflexivity].
Qed.

Lemma jump_path ge lo f st locals cs p xs l m fuel : prepared_insts xs = [] ->
  local_path ge lo [] (at_inst f st locals cs p xs (JGoto (Poll l)) m fuel)
    (enter_at f st locals cs p (Poll l) m fuel).
Proof.
  intro Empty. pose proof (locations ge lo f st locals cs p xs [] (JGoto (Poll l)) m fuel Empty) as Path.
  rewrite app_nil_r in Path. eapply rt_trans; [exact Path|]. apply rt_step. split; [|split; [reflexivity|split; [reflexivity|intros; contradiction]]].
  eapply lstep_local with (s0:=st) (s1:=st) (s2:=st)
    (c':=config_of lo (enter_at f st locals cs p (Poll l) m fuel));
    try apply loses_same; try reflexivity; [apply step_next; reflexivity|apply writes_same].
Qed.

Lemma follow w md ge c l next K m ro u :
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  ready w md c -> reached md ge c l -> local_path ge (layout_of md) [] l next ->
  demands w md K m ro u (lc_frame l) (get_reg S64 RBP u) [] ->
  lreachable ge (layout_of md) l next /\ reached md ge c next /\
  demands w md K m ro u (lc_frame next) (get_reg S64 RBP u) [].
Proof.
  intros Valid Plain Reads Env Ready Reach Path Old.
  destruct (carry_path _ _ _ _ _ _ _ Valid Plain Reads Env Ready Reach Path) as (Later & Fn & Keep).
  split.
  - clear -Path. induction Path as [x y [Step _]|x|x y z _ A _ B]; [now apply rt_step|apply rt_refl|eapply rt_trans; eassumption].
  - split; [exact Later|]. intros n ptr Class Need Free Read d Slot.
    destruct (Keep n Need Class Free d Slot) as [Prev Same]. rewrite Same in Read. rewrite Fn in Class,Slot.
    exact (Old n ptr Class Prev Free Read d Slot).
Qed.
