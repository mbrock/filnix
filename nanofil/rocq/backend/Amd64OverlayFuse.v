(** We take the result of reuse as input to the
    backend. The first field uses the offset from the
    pointer addition. Validation therefore bounds that
    offset too. The remaining fields can use any offsets
    that the validator accepts. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Plan Fuse Abi Amd64Patch Amd64PatchFuse
  Amd64Overlay Amd64OverlayFinal.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition overlays md :=
  exists x d w y fs, md = over_module x d (Field w d y :: fs).

Lemma over_offset x d w y fs :
  valid (over_module x d (Field w d y :: fs)) = Some true -> 0 <= d < 8.
Proof.
  intro Valid. pose proof (over_bounds _ _ _ Valid) as Fields.
  apply Forall_inv in Fields. unfold inside in Fields.
  destruct w; cbn [field_off field_kind field_width width_bytes] in Fields; lia.
Qed.

Definition over_fused x d fs :=
  patch_check 8 x :: FPlain (flight d) :: map field_reuse fs.
Definition over_fblocks x d fs :=
  [mkFBlock (TAtom "entry") [] (over_fused x d fs) JRetVoid].

Definition first_proof := proofs_add (TAtom "chk0") patch_pointer proofs_empty.

Lemma over_reuse_step f single rest :
  inside 8 f ->
  fused_step single first_proof (over_store f) rest = Some (field_reuse f,false).
Proof.
  intro Good.
  exact (reuse_step 8 f single rest ltac:(lia) Good).
Qed.

Lemma over_fields fs single acc :
  Forall (inside 8) fs ->
  fused_insts single (map over_store fs) first_proof acc =
    Some (rev acc ++ map field_reuse fs).
Proof.
  intro Good. revert acc. induction Good as [|f fs InRange Good IH]; intro acc.
  - cbn [map fused_insts]. unfold rev'. now rewrite <- rev_alt, app_nil_r.
  - cbn [map fused_insts]. rewrite (over_reuse_step f single _ InRange).
    cbn [fst snd field_reuse finst_defs fold_left].
    rewrite IH. cbn [rev]. now rewrite <- app_assoc.
Qed.

Lemma over_fusion x d fs single :
  Forall (inside 8) fs ->
  fused_insts single (over_insts x d fs) proofs_empty [] = Some (over_fused x d fs).
Proof.
  intro Good.
  exact (over_fields fs single [FPlain (flight d);patch_check 8 x] Good).
Qed.


Theorem over_fused_blocks x d fs :
  Forall (inside 8) fs ->
  fused_blocks (fn_params (over_function x d fs)) (fn_blocks (over_function x d fs)) =
    Some (over_fblocks x d fs).
Proof.
  intro Good.
  assert (Ready : prepared_insts (over_insts x d fs) = over_insts x d fs).
  { unfold over_insts, prepared_insts. rewrite flat_map_app.
    assert (Tail : prepared_insts (map over_store fs) = map over_store fs).
    { clear Good. unfold prepared_insts. induction fs; [reflexivity|]. cbn [map flat_map over_store prepared_check app].
      now rewrite IHfs. }
    unfold prepared_insts in Tail. cbn [flat_map prepared_check app flight]. rewrite Tail. reflexivity. }
  unfold fused_blocks. cbn [over_function fn_params fn_blocks map prepared_block
                           b_label b_insts b_phis b_jump all_some].
  rewrite Ready, (over_fusion x d fs _ Good). reflexivity.
Qed.

(** ## The body of the plan

    The fused word store, the pointer addition and the
    remaining stores enter the plan in that order. The
    function neither makes a call nor receives variable
    arguments. *)

Definition over_pinsts x d fs := map PInst (over_fused x d fs).
Definition over_pblocks x d fs :=
  [mkPBlock (TAtom "entry") [] (over_pinsts x d fs) (PReturnVoid Registers)].

Lemma over_pblocks_lower sy payload reads x d fs :
  all_some (lower_block sy payload RVoid Registers reads) (over_fblocks x d fs) =
  Some (over_pblocks x d fs).
Proof.
  assert (Fields : all_some (lower_inst sy payload reads) (map field_reuse fs) =
                    Some (map PInst (map field_reuse fs))).
  { induction fs as [|f fs IH]; [reflexivity|].
    cbn [map field_reuse all_some lower_inst]. now rewrite IH. }
  unfold lower_block.
  cbn [over_fblocks all_some patch_check lower_inst over_fused fb_insts flight].
  rewrite Fields. reflexivity.
Qed.

Lemma over_fixed x d fs : variadic_func (over_function x d fs) = false.
Proof.
  unfold variadic_func. cbn [over_function fn_ret fn_blocks b_insts over_insts
                              flight app existsb orb].
  induction fs; [reflexivity|assumption].
Qed.

Lemma over_sites_empty x d fs : setjmp_sites (over_fblocks x d fs) = [].
Proof.
  unfold setjmp_sites. cbn [over_fblocks flat_map fb_insts over_fused patch_check flight app].
  induction fs; [reflexivity|assumption].
Qed.
