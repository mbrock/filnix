(** The backend fuses a check with the first store that
    uses it. It then recovers the original pointer at each
    later store. We prove that it can do this for every
    field in a validated patch, including fields whose
    offsets differ from all earlier ones. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Plan Fuse Abi Amd64Patch Amd64PatchValid.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition patch_pointer := Tmp (TAtom "p").
Definition patch_params := [(P,TAtom "p")].
Definition patch_check n x :=
  FFused (Check 0 n Write 1) (AStore Wl 0 (Const x) (AtValue patch_pointer)).
Definition field_reuse f :=
  FReused (AStore (field_width (field_kind f)) (field_off f)
    (Const (field_value f)) (AtValue patch_pointer)).
Definition patch_fused n x fs := patch_check n x :: map field_reuse fs.
Definition patch_blocks n x fs :=
  [mkFBlock (TAtom "entry") [] (patch_fused n x fs) JRetVoid].

Lemma inside_disp n f :
  n <= 2147483647 -> inside n f ->
  -2147483648 <= field_off f <= 2147483647.
Proof.
  destruct f as [[] d v]; unfold inside; cbn [field_kind field_off field_width width_bytes]; lia.
Qed.

Lemma prepared_fields fs :
  prepared_insts (map write_field fs) = map write_field fs.
Proof.
  induction fs as [|f fs IH]; [reflexivity|]. unfold prepared_insts in *.
  cbn [flat_map map write_field app prepared_check]. now rewrite IH.
Qed.

Definition span_proof := proofs_add (TAtom "span") patch_pointer proofs_empty.

Lemma reuse_step n f single rest :
  n <= 2147483647 -> inside n f ->
  fused_step single span_proof (write_field f) rest = Some (field_reuse f,false).
Proof.
  intros Size Good. destruct (inside_disp _ _ Size Good) as [Lo Hi].
  change ((if (-2147483648 <=? field_off f) && (field_off f <=? 2147483647)
           then Some (field_reuse f,false) else None) = Some (field_reuse f,false)).
  now rewrite (proj2 (Z.leb_le _ _) Lo), (proj2 (Z.leb_le _ _) Hi).
Qed.

Lemma reuse_fields n fs single acc :
  n <= 2147483647 -> Forall (inside n) fs ->
  fused_insts single (map write_field fs) span_proof acc =
    Some (rev acc ++ map field_reuse fs).
Proof.
  intros Size Good. revert acc. induction Good as [|f fs InRange Good IH]; intro acc.
  - cbn [map fused_insts]. unfold rev'. now rewrite <- rev_alt, app_nil_r.
  - cbn [map fused_insts]. rewrite (reuse_step n f single _ Size InRange).
    cbn [fst snd field_reuse finst_defs fold_left].
    rewrite IH. cbn [rev]. now rewrite <- app_assoc.
Qed.

Lemma patch_fusion n x fs single :
  8 <= n <= 2147483647 -> Forall (inside n) fs ->
  fused_insts single (patch_insts n x fs) proofs_empty [] = Some (patch_fused n x fs).
Proof.
  intros [Lo Hi] Good.
  assert (First : fused_step single proofs_empty
    (Let (TAtom "span") A (Check 0 n Write 1) [patch_pointer])
    (RawStore Wl 0 (Const x) (Tmp (TAtom "span")) :: map write_field fs) =
      Some (patch_check n x,true)).
  { unfold fused_step.
    cbn [reusable fused_inst emitted_check proven_access].
    rewrite (proj2 (Z.ltb_lt 0 n) ltac:(lia)), (proj2 (Z.leb_le _ _) Hi). reflexivity. }
  cbn [patch_insts app fused_insts inst_def_first inst_temp_defs].
  change (proofs_kill (TAtom "span") proofs_empty) with proofs_empty.
  unfold patch_pointer in First. rewrite First.
  exact (reuse_fields n fs single [patch_check n x] Hi Good).
Qed.

Theorem patch_fused_blocks n x fs :
  8 <= n <= 2147483647 -> Forall (inside n) fs ->
  fused_blocks (fn_params (patch_function n x fs)) (fn_blocks (patch_function n x fs)) =
    Some (patch_blocks n x fs).
Proof.
  intros Size Good.
  assert (Ready : prepared_insts (patch_insts n x fs) = patch_insts n x fs).
  { unfold patch_insts, prepared_insts. rewrite flat_map_app.
    pose proof (prepared_fields fs) as Same. unfold prepared_insts in Same.
    rewrite Same. reflexivity. }
  unfold fused_blocks. cbn [patch_function fn_params fn_blocks map prepared_block
                           b_label b_insts b_phis b_jump all_some].
  rewrite Ready, (patch_fusion n x fs _ Size Good). reflexivity.
Qed.

(** ## Lowering the block

    Lowering wraps each fused instruction in a plan
    instruction. The symbols and the analysis of auxiliary
    reads can take any values because the block makes
    no calls and stores only integers. *)

Definition patch_pinsts n x fs := map PInst (patch_fused n x fs).
Definition patch_pblocks n x fs :=
  [mkPBlock (TAtom "entry") [] (patch_pinsts n x fs) (PReturnVoid Registers)].

Lemma patch_pblocks_lower sy payload reads n x fs :
  all_some (lower_block sy payload RVoid Registers reads) (patch_blocks n x fs) =
  Some (patch_pblocks n x fs).
Proof.
  assert (Fields : all_some (lower_inst sy payload reads) (map field_reuse fs) =
                    Some (map PInst (map field_reuse fs))).
  { induction fs as [|f fs IH]; [reflexivity|].
    cbn [map field_reuse all_some lower_inst]. now rewrite IH. }
  unfold lower_block. cbn [patch_blocks all_some patch_check lower_inst patch_fused fb_insts].
  rewrite Fields. reflexivity.
Qed.

Lemma patch_fixed n x fs :
  variadic_func (patch_function n x fs) = false.
Proof.
  unfold variadic_func. cbn [patch_function fn_ret fn_blocks b_insts patch_insts app
                              existsb orb].
  induction fs; [reflexivity|assumption].
Qed.

Lemma patch_sites_empty n x fs : setjmp_sites (patch_blocks n x fs) = [].
Proof.
  unfold setjmp_sites. cbn [patch_blocks flat_map fb_insts patch_fused patch_check app].
  induction fs; [reflexivity|assumption].
Qed.

(** A wider span can pass validation but fail fusion even
    when the function writes only its first word. *)
Example patch_immediate_limit sy :
  valid (patch_module (2^31) 0 []) = Some true /\
  lower_function sy (patch_function (2^31) 0 []) = None.
Proof. split; reflexivity. Qed.
