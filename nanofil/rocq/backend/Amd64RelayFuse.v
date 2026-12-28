(** We connect the two remaining checks in the IR
    to the instructions that the emitter will select.
    A half check keeps its direction. A renewal
    becomes a full check at the store, so the proof
    must account for its failure path as well. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Plan Fuse Abi Amd64Patch Amd64PatchFuse
  Amd64Overlay Amd64OverlayFuse Amd64TwinWords Amd64Access Amd64TwinFuse Amd64WordMoves
  Amd64MovesFuse Amd64CopyLoop Amd64CopyFuse Amd64Relay.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition relay_program d ws := relay_loop (relay_body d ws).
Definition relay_side d := if d =? 0 then None else Some (other_bound d).

Definition load_word := FFused (Check 0 8 Read 1) (ALoad (TAtom "y") L LdL 0 (AtValue (operand Base))).
Definition send_word to := AStore Wl 0 (Tmp (TAtom "y")) (AtValue (operand to)).
Definition guarded_word side := FFused (aligned_check side 8 Write 1) (send_word Derived).
Definition repeat_word to := FReused (send_word to).

Definition relay_fused d side ws :=
  load_word :: FPlain (flight d) :: guarded_word side ::
  map repeat_word ws ++ map FPlain copy_count.

Definition relay_fblocks d side ws :=
  [mkFBlock (TAtom "entry") [] [] to_loop;
   mkFBlock (TAtom "loop") copy_phi (relay_fused d side ws) copy_branch;
   mkFBlock (TAtom "exit") [] [] JRetVoid].

Lemma repeat_access single to rest :
  fused_step single both_proofs (relay_write to) rest = Some (repeat_word to,false).
Proof. now destruct to. Qed.

Lemma repeat_fused single ws acc :
  fused_insts single (map relay_write ws ++ copy_count) both_proofs acc =
    Some (rev acc ++ map repeat_word ws ++ map FPlain copy_count).
Proof.
  revert acc. induction ws as [|to ws IH]; intro acc.
  - change (Some (rev' (rev (map FPlain copy_count) ++ acc)) =
        Some (rev acc ++ map FPlain copy_count)).
    unfold rev'. now rewrite <- rev_alt, rev_app_distr, rev_involutive.
  - cbn [map app fused_insts]. rewrite repeat_access.
    cbn [fst snd repeat_word send_word finst_defs fold_left].
    rewrite IH. cbn [rev]. now rewrite <- app_assoc.
Qed.

Lemma prepare_relay d ws :
  prepared_insts (relay_body d ws ++ copy_count) =
    relay_load d ++ second_check (relay_side d) ::
    relay_write Derived :: map relay_write ws ++ copy_count.
Proof.
  assert (Tail : prepared_insts (map relay_write ws ++ copy_count) =
                   map relay_write ws ++ copy_count).
  { unfold prepared_insts. induction ws; [reflexivity|].
    cbn [map app flat_map relay_write relay_use prepared_check]. now rewrite IHws. }
  unfold prepared_insts in *. unfold relay_body, relay_proof, relay_side.
  destruct (d =? 0); cbn [relay_load flat_map app second_check prepared_check].
  all: rewrite Tail; reflexivity.
Qed.

Theorem fused_relay d ws :
  let f := relay_program d ws in
  fused_blocks (fn_params f) (fn_blocks f) = Some (relay_fblocks d (relay_side d) ws).
Proof.
  intro f. unfold f, relay_program, fused_blocks.
  cbn [relay_loop relay_trip fn_params fn_blocks map prepared_block
       b_label b_insts b_phis b_jump all_some].
  rewrite prepare_relay.
  assert (Whole : forall single side,
    fused_insts single (relay_load d ++ second_check side ::
      relay_write Derived :: map relay_write ws ++ copy_count)
      proofs_empty [] = Some (relay_fused d side ws)).
  { intros single side. pose proof (repeat_fused single ws
      [guarded_word side; FPlain (flight d); load_word]) as Tail.
    destruct side; exact Tail. }
  now rewrite Whole.
Qed.

(** ## From fused instructions to the plan

    These instructions require no calls or stack
    objects. The plan retains the count [[phi]]
    and the poll on the backedge. *)

Definition relay_pinsts d side ws := map PInst (relay_fused d side ws).

Definition relay_pblocks d side ws :=
  [mkPBlock (TAtom "entry") [] [] (PJump to_loop);
   mkPBlock (TAtom "loop") copy_phi (relay_pinsts d side ws) (PJump copy_branch);
   mkPBlock (TAtom "exit") [] [] (PReturnVoid Registers)].

Lemma relay_blocks_lower sy payload reads d side ws :
  all_some (lower_block sy payload RVoid Registers reads) (relay_fblocks d side ws) =
    Some (relay_pblocks d side ws).
Proof.
  assert (Tail : all_some (lower_inst sy payload reads)
      (map repeat_word ws ++ map FPlain copy_count) =
      Some (map PInst (map repeat_word ws ++ map FPlain copy_count))).
  { induction ws; [reflexivity|].
    cbn [map app repeat_word all_some lower_inst]. now rewrite IHws. }
  unfold lower_block.
  cbn [relay_fblocks relay_fused all_some load_word guarded_word lower_inst fb_insts flight].
  rewrite Tail. reflexivity.
Qed.

Lemma relay_fixed d ws : variadic_func (relay_program d ws) = false.
Proof.
  unfold variadic_func.
  cbn [relay_program relay_loop relay_trip fn_ret fn_blocks b_insts relay_body
       relay_load app map existsb orb].
  induction ws; [|exact IHws]. unfold relay_proof. now destruct (d =? 0).
Qed.

Lemma relay_empty_sites d side ws : setjmp_sites (relay_fblocks d side ws) = [].
Proof.
  unfold setjmp_sites.
  cbn [relay_fblocks flat_map fb_insts relay_fused load_word guarded_word app].
  induction ws; [reflexivity|exact IHws].
Qed.
