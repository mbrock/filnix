(** The two pointers share an object and can have different
    addresses. We follow the shared [[lower]] through the
    layout and the two addresses through instruction
    selection. Each additional store contributes one read
    of the pointer that supplies its destination. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse FrameSlots Abi Layout Regs Amd64Survives
  Amd64Patch Amd64PatchFuse Amd64PatchBlocks Amd64Overlay Amd64OverlayFuse Amd64OverlayFrame
  Amd64OverlayBlocks Amd64TwinWords Amd64TwinFuse Amd64TwinPlan.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Lemma twin_params x d y side ws : body_params (twin_function x d y side ws) = patch_params.
Proof. unfold body_params. rewrite twin_fixed. reflexivity. Qed.

Lemma twin_no_setjmp x d y side ws : setjmp_func (twin_function x d y side ws) = false.
Proof.
  unfold setjmp_func. destruct side.
  all: cbn [twin_function twin_insts fn_blocks b_insts existsb orb app flight second_check];
    induction ws; [reflexivity|exact IHws].
Qed.

Lemma twin_shared x d y side ws :
  shared_flights (twin_function x d y side ws) = [(TAtom "a",TAtom "p")].
Proof.
  unfold shared_flights. rewrite twin_no_setjmp.
  assert (Names : defined_names (fn_params (twin_function x d y side ws))
    (fn_blocks (twin_function x d y side ws)) = defined_names patch_params
    (fn_blocks (twin_function 0 0 0 None []))).
  { unfold defined_names. destruct side.
    all: cbn [twin_function twin_insts second_check fn_params fn_blocks map flat_map
              b_phis b_insts app]; induction ws; [reflexivity|exact IHws]. }
  rewrite Names. clear Names. destruct side.
  all: cbn [twin_function fn_params fn_blocks twin_insts b_insts fold_left app
            second_check flight_param_lowers_acc flight];
    induction ws; [reflexivity|exact IHws].
Qed.

Definition twin_tm := nm_add (TAtom "chk1") 3%nat over_tm.
Definition twin_cm := zmap_add_nat 3 A over_cm.
Definition twin_rev := TAtom "chk1" :: over_rev.

Lemma twin_numbers x d y side ws :
  let f := twin_function x d y side ws in
  number_func_blocks (fn_blocks f)
    (number_params (body_params f) (nm_empty, ZMap.empty class, [], O)) =
      (twin_tm, twin_cm, twin_rev, 4%nat).
Proof.
  cbn zeta. rewrite twin_params. destruct side.
  all: cbn [twin_function fn_blocks twin_insts b_insts b_phis app number_func_blocks
            number_block_insts number_inst_defs inst_temp_defs flight second_check];
    induction ws; [reflexivity|assumption].
Qed.

Fixpoint subsequent i ws :=
  match ws with
  | [] => []
  | w :: rest => EPlain i (PInst (twin_reuse w)) :: subsequent (i + 1) rest
  end.


(** ## When instruction selection combines the addition and the check

    A full check of the derived pointer can absorb the
    addition when no other instruction reads that pointer.
    A half check always leaves the two instructions
    separate. We count the uses in the actual plan. *)

Fixpoint uses_of to (ws : list write_to) : Z :=
  match ws with
  | [] => 0
  | (which,_) :: rest =>
      match to,which with
      | Base,Base | Derived,Derived => uses_of to rest + 1
      | _,_ => uses_of to rest
      end
  end.

Lemma uses_nonnegative to ws : 0 <= uses_of to ws.
Proof.
  induction ws as [|[p x] ws IH]; [reflexivity|].
  destruct p,to; cbn [uses_of]; lia.
Qed.

Lemma subsequent_reads ws acc :
  name_reads (TAtom "a") (count_pinsts_reads (map PInst (map twin_reuse ws)) acc) =
    name_reads (TAtom "a") acc + uses_of Derived ws.
Proof.
  revert acc. induction ws as [|[to x] ws IH]; intro acc.
  - cbn [map count_pinsts_reads uses_of]. now rewrite Z.add_0_r.
  - destruct to; cbn [map count_pinsts_reads uses_of]; rewrite IH.
    + change (pinst_uses (PInst (twin_reuse (Base, x)))) with [TAtom "p"]. cbn [bump_names_count].
      unfold name_reads, bump_name_count. now rewrite nm_find_add.
    + change (pinst_uses (PInst (twin_reuse (Derived, x)))) with [TAtom "a"]. cbn [bump_names_count].
      unfold name_reads, bump_name_count. rewrite nm_find_add. change (name_eqb (TAtom "a") (TAtom "a")) with true.
      destruct (nm_find (TAtom "a") acc); lia.
Qed.

Lemma derived_reads x d y side ws :
  name_reads (TAtom "a") (plan_read_counts_acc (twin_pblocks x d y side ws) nm_empty) =
    1 + uses_of Derived ws.
Proof.
  cbn [plan_read_counts_acc twin_pblocks twin_pinsts pb_insts pb_jump pb_phis
       twin_fused map count_pinsts_reads bump_names_count pjump_uses].
  rewrite subsequent_reads. reflexivity.
Qed.

Definition combines (side : option bound) ws :=
  match side with Some _ => false | None => uses_of Derived ws =? 0 end.

Definition combined_store d y :=
  EFlightFused 1 2 (TAtom "a") Add [FAddress (operand Base);FValue (Const d)]
    (LowerOf (operand Base)) (mkKind 8 true 1) (word_store Derived y).

Definition twin_instructions x d y side ws :=
  EPlain 0 (PInst (patch_check 8 x)) ::
  if combines side ws then combined_store d y :: subsequent 3 ws else
  EPlain 1 (PInst (FPlain (flight d))) ::
    EPlain 2 (PInst (twin_guard side y)) :: subsequent 3 ws.

Definition twin_eblocks x d y side ws :=
  [mkEBlock (TAtom "entry") [] (twin_instructions x d y side ws)
    (EJumpPlain (PReturnVoid Registers))].

Lemma subsequent_indices reads ws i acc :
  build_einsts_rev reads i (map PInst (map twin_reuse ws)) acc =
  rev (subsequent i ws) ++ acc.
Proof.
  revert i acc. induction ws as [|w ws IH]; intros i acc; [reflexivity|].
  cbn [map subsequent rev]. rewrite <- app_assoc.
  destruct ws; [reflexivity|apply IH].
Qed.



Lemma twin_selection reads d y side ws :
  name_reads (TAtom "a") reads = 1 + uses_of Derived ws ->
  try_fuse_flight reads 1 (PInst (FPlain (flight d))) 2 (PInst (twin_guard side y)) =
    if combines side ws then Some (combined_store d y) else None.
Proof.
  intro Reads. destruct side as [b|]; [reflexivity|].
  change ((if (name_reads (TAtom "a") reads =? 1) && true
           then Some (combined_store d y) else None) =
          if uses_of Derived ws =? 0 then Some (combined_store d y) else None).
  rewrite Reads, andb_true_r. destruct (1 + uses_of Derived ws =? 1) eqn:One.
  - apply Z.eqb_eq in One. rewrite (proj2 (Z.eqb_eq (uses_of Derived ws) 0) ltac:(lia)).
    reflexivity.
  - apply Z.eqb_neq in One. rewrite (proj2 (Z.eqb_neq (uses_of Derived ws) 0) ltac:(lia)).
    reflexivity.
Qed.

Lemma twin_indices reads x d y side ws :
  name_reads (TAtom "a") reads = 1 + uses_of Derived ws ->
  build_einsts_rev reads 0 (twin_pinsts x d y side ws) [] =
    rev (twin_instructions x d y side ws).
Proof.
  intro Reads. unfold twin_instructions, twin_pinsts, twin_fused.
  cbn [map rev build_einsts_rev Z.add Pos.add].
  rewrite (twin_selection reads d y side ws Reads).
  destruct (combines side ws).
  - cbn [rev]. rewrite <- app_assoc, <- (subsequent_indices reads). reflexivity.
  - cbn [rev]. rewrite <- !app_assoc, <- (subsequent_indices reads). now destruct ws.
Qed.


Theorem twin_selected x d y side ws :
  allocated_blocks (twin_plan x d y side ws) = twin_eblocks x d y side ws.
Proof.
  unfold allocated_blocks. cbn [twin_plan pl_blocks twin_pblocks build_eblocks_acc].
  unfold build_eblock. cbn [pb_jump pb_label pb_insts pb_phis].
  rewrite twin_indices by apply derived_reads.
  unfold rev'. rewrite <- !rev_alt, rev_involutive. reflexivity.
Qed.

(** ## Numbered register uses

    When the selector combines the instructions, the
    allocator sees two reads of the argument and no
    definition of the derived address. Otherwise it sees
    the definition and at least one read of the address. *)

Definition pointer_id to := match to with Base => 0%nat | Derived => 2%nat end.
Definition use_address to := mkRInst [pointer_id to] [] RCallNone.
Definition use_destination (w : write_to) := use_address (fst w).
Definition use_pair := mkRInst [0%nat;0%nat] [] RCallNone.

Definition twin_requests side ws :=
  use_pointer ::
  if combines side ws then use_pair :: map use_destination ws
  else derive_pointer :: use_address Derived :: map use_destination ws.

Definition twin_rblocks side ws :=
  [mkRBlock 0 [] [] (twin_requests side ws) []].

Lemma numbered_tail i ws acc :
  einsts_to_r_acc twin_tm (subsequent i ws) acc =
    rev acc ++ map use_destination ws.
Proof.
  revert i acc. induction ws as [|[to x] ws IH]; intros i acc.
  - cbn [subsequent einsts_to_r_acc map]. unfold rev'. now rewrite <- rev_alt, app_nil_r.
  - cbn [subsequent einsts_to_r_acc map]. rewrite IH.
    cbn [rev]. rewrite <- app_assoc. now destruct to.
Qed.

Theorem twin_numbered x d y side ws bm :
  eblocks_to_r_acc twin_tm bm 0 (twin_eblocks x d y side ws) [] = twin_rblocks side ws.
Proof.
  unfold twin_rblocks, twin_requests.
  cbn [eblocks_to_r_acc twin_eblocks eb_insts twin_instructions einsts_to_r_acc].
  destruct (combines side ws); cbn [einsts_to_r_acc]; rewrite numbered_tail; reflexivity.
Qed.
