(** The backend fuses each of the first two checks with
    its own store. It replaces each subsequent proof name
    with the pointer that supplied it. The same translation
    works when the optimizer has already removed one bound
    from the second check. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Plan Fuse Abi Amd64Patch Amd64PatchFuse
  Amd64Overlay Amd64OverlayFuse Amd64TwinWords Amd64Access.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition word_store to x := AStore Wl 0 (Const x) (AtValue (operand to)).

Definition twin_guard side y :=
  FFused (aligned_check side 8 Write 1) (word_store Derived y).

Definition twin_reuse (w : write_to) := FReused (word_store (fst w) (snd w)).

Definition twin_fused x d y side ws :=
  patch_check 8 x :: FPlain (flight d) :: twin_guard side y :: map twin_reuse ws.

Definition twin_fblocks x d y side ws :=
  [mkFBlock (TAtom "entry") [] (twin_fused x d y side ws) JRetVoid].

Definition both_proofs := proofs_add (TAtom "chk1") (operand Derived) first_proof.

Lemma reuse_either w single rest :
  fused_step single both_proofs (twin_store w) rest = Some (twin_reuse w,false).
Proof. now destruct w as [[] x]. Qed.

Lemma fuse_tail ws single acc :
  fused_insts single (map twin_store ws) both_proofs acc =
    Some (rev acc ++ map twin_reuse ws).
Proof.
  revert acc. induction ws as [|w ws IH]; intro acc.
  - cbn [map fused_insts]. unfold rev'. now rewrite <- rev_alt, app_nil_r.
  - cbn [map fused_insts]. rewrite reuse_either.
    cbn [fst snd twin_reuse word_store finst_defs fold_left].
    rewrite IH. cbn [rev]. now rewrite <- app_assoc.
Qed.

Lemma twin_fusion x d y side ws single :
  fused_insts single (twin_insts x d y side ws) proofs_empty [] =
    Some (twin_fused x d y side ws).
Proof.
  pose proof (fuse_tail ws single [twin_guard side y;FPlain (flight d);patch_check 8 x]) as Tail.
  destruct side; exact Tail.
Qed.


Lemma twin_prepared x d y side ws :
  prepared_insts (twin_insts x d y side ws) = twin_insts x d y side ws.
Proof.
  assert (Tail : prepared_insts (map twin_store ws) = map twin_store ws).
  { unfold prepared_insts. induction ws; [reflexivity|].
    cbn [map flat_map twin_store prepared_check app]. now rewrite IHws. }
  unfold prepared_insts in *. destruct side;
    cbn [twin_insts flat_map prepared_check app flight second_check]; now rewrite Tail.
Qed.

Theorem twin_fused_blocks x d y side ws :
  let f := twin_function x d y side ws in
  fused_blocks (fn_params f) (fn_blocks f) = Some (twin_fblocks x d y side ws).
Proof.
  intro f. unfold f, fused_blocks.
  cbn [twin_function fn_params fn_blocks map prepared_block
       b_label b_insts b_phis b_jump all_some].
  rewrite twin_prepared, twin_fusion. reflexivity.
Qed.

(** ## Lowering the block

    The stores introduce no calls or result temporaries.
    The plan keeps one instruction for each fused store,
    the addition and each remaining store. *)

Definition twin_pinsts x d y side ws := map PInst (twin_fused x d y side ws).
Definition twin_pblocks x d y side ws :=
  [mkPBlock (TAtom "entry") [] (twin_pinsts x d y side ws) (PReturnVoid Registers)].

Lemma twin_pblocks_lower sy payload reads x d y side ws :
  all_some (lower_block sy payload RVoid Registers reads) (twin_fblocks x d y side ws) =
  Some (twin_pblocks x d y side ws).
Proof.
  assert (Tail : all_some (lower_inst sy payload reads) (map twin_reuse ws) =
                    Some (map PInst (map twin_reuse ws))).
  { induction ws as [|w ws IH]; [reflexivity|].
    cbn [map twin_reuse all_some lower_inst]. now rewrite IH. }
  unfold lower_block.
  cbn [twin_fblocks all_some patch_check twin_guard lower_inst twin_fused fb_insts flight].
  rewrite Tail. reflexivity.
Qed.

Lemma twin_fixed x d y side ws : variadic_func (twin_function x d y side ws) = false.
Proof.
  unfold variadic_func. destruct side.
  all: cbn [twin_function fn_ret fn_blocks b_insts twin_insts flight second_check app existsb orb];
    induction ws; [reflexivity|assumption].
Qed.

Lemma twin_sites_empty x d y side ws : setjmp_sites (twin_fblocks x d y side ws) = [].
Proof.
  unfold setjmp_sites.
  cbn [twin_fblocks flat_map fb_insts twin_fused patch_check twin_guard flight app].
  induction ws; [reflexivity|assumption].
Qed.
