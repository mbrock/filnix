(** We prove exactly which instructions reach
    register allocation. The emitter keeps a half
    check separate from the addition. With a full
    check it can combine them if no later store
    needs the derived pointer. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse FrameSlots Abi Layout Regs Amd64Survives
  Amd64PatchFuse Amd64PatchBlocks Amd64EmitReuse Amd64WordMoves
  Amd64MovesFuse Amd64MovesPlan Amd64MovesBlocks Amd64CopyLoop
  Amd64CopyFuse Amd64CopyLive Amd64CopyPlan Amd64CopyTouches Amd64CopyBlocks
  Amd64Overlay Amd64TwinWords Amd64Relay Amd64RelayFuse Amd64RelayPlan Amd64RelayTouches
  Amd64RelayReads.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition fold_address (side : option bound) ws :=
  match side with Some _ => false | None => store_count Derived ws =? 0 end.

Definition folded_store d :=
  EFlightFused 1 2 (TAtom "a") Add [FAddress (operand Base);FValue (Const d)]
    (LowerOf (operand Base)) (mkKind 8 true 1) (send_word Derived).

Fixpoint extra_sites i ws :=
  match ws with
  | [] => []
  | to :: rest => EPlain i (PInst (repeat_word to)) :: extra_sites (i+1) rest
  end.

Definition relay_middle d side ws :=
  if fold_address side ws then [folded_store d] else
  [EPlain 1 (PInst (FPlain (flight d))); EPlain 2 (PInst (guarded_word side))].

Definition relay_instructions d side ws :=
  EPlain 0 (PInst load_word) ::
    relay_middle d side ws ++ extra_sites 3 ws ++ [copy_sub (past_stores 3 ws)].

Definition relay_eblocks d side ws :=
  [mkEBlock (TAtom "entry") [] [] (EJumpPlain (PJump to_loop));
   mkEBlock (TAtom "loop") copy_phi (relay_instructions d side ws) copy_jump;
   mkEBlock (TAtom "exit") [] [] (EJumpPlain (PReturnVoid Registers))].

Lemma extra_indices reads ws i acc :
  let j := past_stores i ws in
  build_einsts_rev reads i (map PInst (map repeat_word ws ++ map FPlain copy_count)) acc =
    copy_cmp (j+1) :: copy_sub j :: rev (extra_sites i ws) ++ acc.
Proof.
  revert i acc. induction ws as [|to ws IH]; intros i acc.
  - unfold past_stores. rewrite Z.add_0_r. reflexivity.
  - cbn [map extra_sites rev]. rewrite <- app_assoc, past_cons.
    destruct ws; [apply IH|apply IH].
Qed.

Lemma relay_selection reads d side ws :
  name_reads (TAtom "a") reads = 1 + store_count Derived ws ->
  try_fuse_flight reads 1 (PInst (FPlain (flight d))) 2 (PInst (guarded_word side)) =
    if fold_address side ws then Some (folded_store d) else None.
Proof.
  intro Reads. destruct side as [b|]; [reflexivity|].
  change ((if (name_reads (TAtom "a") reads =? 1) && true
           then Some (folded_store d) else None) =
          if store_count Derived ws =? 0 then Some (folded_store d) else None).
  rewrite Reads, andb_true_r.
  replace (1 + store_count Derived ws =? 1) with (store_count Derived ws =? 0)
    by (apply Bool.eq_true_iff_eq; rewrite !Z.eqb_eq; lia).
  reflexivity.
Qed.


Lemma relay_indices reads d side ws :
  name_reads (TAtom "a") reads = 1 + store_count Derived ws ->
  build_einsts_rev reads 0 (relay_pinsts d side ws) [] =
    copy_cmp (past_stores 3 ws+1) :: rev (relay_instructions d side ws).
Proof.
  intro Reads. unfold relay_instructions, relay_middle, relay_pinsts, relay_fused.
  cbn [map rev build_einsts_rev Z.add Pos.add].
  rewrite (relay_selection reads d side ws Reads).
  destruct (fold_address side ws).
  - cbn [rev app]. rewrite rev_app_distr, <- app_assoc.
    cbn [rev app]. rewrite <- (extra_indices reads). reflexivity.
  - cbn [rev app]. rewrite rev_app_distr, <- !app_assoc.
    cbn [rev app]. rewrite <- (extra_indices reads). now destruct ws.
Qed.


Theorem relay_selected d side ws :
  allocated_blocks (relay_plan d side ws) = relay_eblocks d side ws.
Proof.
  unfold allocated_blocks. cbn [relay_plan pl_blocks].
  pose proof (relay_reads d side ws) as [Reads [Twice Once]].
  remember (plan_read_counts_acc (relay_pblocks d side ws) nm_empty) as reads.
  cbn [relay_pblocks build_eblocks_acc].
  unfold build_eblock. cbn [pb_jump pb_label pb_insts pb_phis].
  rewrite relay_indices by assumption.
  cbn [copy_branch b_jump copy_trip copy_sub copy_cmp to_loop build_einsts_rev].
  rewrite Twice, Once. unfold rev'. rewrite <- !rev_alt.
  cbn [rev]. rewrite rev_involutive.
  unfold relay_eblocks, relay_instructions.
  rewrite app_assoc. change (EPlain 0 (PInst load_word) ::
    (relay_middle d side ws ++ extra_sites 3 ws) ++ [copy_sub (past_stores 3 ws)])
    with ((EPlain 0 (PInst load_word) :: relay_middle d side ws ++ extra_sites 3 ws)
      ++ [copy_sub (past_stores 3 ws)]).
  rewrite rev_app_distr. reflexivity.
Qed.

(** ## Register uses

    The loop reads the pointer both for the load
    and for the addition. Each store reads the
    loaded word and one of the two addresses. *)

Definition relay_operand to :=
  mkRInst [4%nat;match to with Base => O | Derived => 5%nat end] [] RCallNone.

Definition relay_decrement := mkRInst [2%nat] [7%nat] RCallNone.

Definition relay_operands ws :=
  mkRInst [0%nat] [4%nat] RCallNone ::
  mkRInst [0%nat;0%nat] [5%nat] RCallNone ::
  relay_operand Derived :: map relay_operand ws ++ [relay_decrement].

Definition relay_rblocks ws :=
  [mkRBlock 0 [(1%nat,false)] [] [] [];
   mkRBlock 1 [(1%nat,true);(2%nat,false)]
     [(2%nat,[(0%nat,Some 1%nat);(1%nat,Some 7%nat)])] (relay_operands ws) [7%nat];
   mkRBlock 2 [] [] [] []].

Lemma extra_numbered i ws tail acc :
  einsts_to_r_acc relay_tm (extra_sites i ws ++ [copy_sub tail]) acc =
    rev acc ++ map relay_operand ws ++ [relay_decrement].
Proof.
  revert i acc. induction ws as [|[] ws IH]; intros i acc.
  - cbn [extra_sites einsts_to_r_acc map app]. unfold rev'. now rewrite <- rev_alt.
  - cbn [extra_sites einsts_to_r_acc map app]. rewrite IH.
    cbn [rev]. rewrite <- app_assoc. reflexivity.
  - cbn [extra_sites einsts_to_r_acc map app]. rewrite IH.
    cbn [rev]. rewrite <- app_assoc. reflexivity.
Qed.

Theorem relay_numbered d side ws :
  fold_address side ws = false ->
  let ebs := relay_eblocks d side ws in
  eblocks_to_r_acc relay_tm (number_eblocks_labels ebs O nm_empty) 0 ebs [] =
    relay_rblocks ws.
Proof.
  intro Split. unfold relay_eblocks, relay_instructions, relay_middle.
  rewrite Split. cbn [eblocks_to_r_acc eb_insts app einsts_to_r_acc].
  rewrite extra_numbered. reflexivity.
Qed.
