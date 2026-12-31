(** A [[check]] may follow source locations that emit no code. The
    public arguments and the live pointer slots still justify its inputs. *)
From Stdlib Require Import List Relations ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Located LocatedAllocation LocatedNeed Gimso SelectRep SelectCopy SelectJump
  SelectDriver SelectLiveness SelectRetained SelectRuntime SelectWindows Amd64Machine Amd64Word Fuse.
From Backend Require PacketRoot SelectTyped.
From Backend Require Import SelectFragment SelectInv Layout.
Import ListNotations.
Local Open Scope Z_scope.

Lemma inputs w md c : PacketRoot.Generic.ready w md c -> SelectTyped.inputs_ok md c.
Proof.
  intro Ready. destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as
    (M & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & args & pl & rc & K & ro & _ & _ & _ & _ & _ & _ & _ & _ &
      (_ & _ & _ & Ptr & Canon) & _).
  exact (conj M (conj (PacketRoot.Generic.initial_bytes _ _ _ Ready) (conj Ptr Canon))).
Qed.

(** The IR computes the address before the processor writes the result.
    A source slot needed after that computation was already live at the
    start of the group. This puts both steps under one successor rule. *)
Lemma prefix md ge c l mid next s u v :
  let lo := layout_of md in
  program_ok md ge -> In (IFunc (call_function c)) md -> reached md ge c l ->
  local_path ge lo [] l mid -> private_step ge lo s mid u next v ->
  private_effect s l u next v -> lf_locals (lc_frame next) = lf_locals (lc_frame l) ->
  pending_locals next = pending_locals l -> private_step ge lo s l u next v.
Proof.
  intros lo (V & Plain & Reads & Env) M Path Strip [_ (results & Steps & (_ & _ & Words) & Write & Slots)] Effect Locals Pending.
  destruct (carry_path_member _ _ _ _ _ _ V Plain Reads Env M Path Strip) as (_ & Fn & Keep).
  split; [exact Effect|]. exists results. split; [eapply rt_trans; [apply local_prefix; exact Strip|exact Steps]|].
  split; [split; [exact Locals|]; split; [exact Pending|now rewrite Fn in Words]|].
  split; [unfold writes_lower in Write; now rewrite Fn in Write|].
  intros n d cap Slot Align Value. rewrite <- Fn in Slot.
  destruct (Slots n d cap Slot Align Value) as [Same|[(src & p & off & Member & Need & Read & Cap & Home & Bits)|Zero]]; auto.
  right. left. exists src,p,off. assert (Temp : In (src,P) (function_temps (lf_fn (lc_frame mid)))).
  { unfold lo,layout_of in Member. now rewrite allocated_inventory in Member. }
  destruct (Keep src Need Temp ltac:(tauto) off Home) as [Before Eq].
  fold lo in Eq. rewrite Eq in Read. rewrite Fn in Member,Home. auto 8.
Qed.

Lemma follow w md ge c l next K m ro u :
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  In (IFunc (call_function c)) md -> reached md ge c l -> local_path ge (layout_of md) [] l next ->
  demands w md K m ro u (lc_frame l) (get_reg S64 RBP u) [] ->
  lreachable ge (layout_of md) l next /\ reached md ge c next /\
  demands w md K m ro u (lc_frame next) (get_reg S64 RBP u) [].
Proof.
  intros Valid Plain Reads Env Ready Reach Path Old.
  destruct (carry_path_member _ _ _ _ _ _ Valid Plain Reads Env Ready Reach Path) as (Later & Fn & Keep).
  split.
  - clear -Path. induction Path as [x y [Step _]|x|x y z _ A _ B]; [now apply rt_step|apply rt_refl|eapply rt_trans; eassumption].
  - split; [exact Later|]. intros n ptr Class Need Free Read d Slot.
    destruct (Keep n Need Class Free d Slot) as [Prev Same]. rewrite Same in Read. rewrite Fn in Class,Slot.
    exact (Old n ptr Class Prev Free Read d Slot).
Qed.
