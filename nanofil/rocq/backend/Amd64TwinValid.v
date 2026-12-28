(** The validator tells us whether an earlier word supplies
    the missing bound of a [[half_check|half check]]. We
    recover that decision from the validation result before
    looking at the assembly. It depends only on the pointer
    addition and the first check. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile
  PizlonateEvidenceProof Amd64Compiled Amd64Patch Amd64Overlay Amd64OverlayValid Amd64TwinWords.
From Backend Require PizlonateProof.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma twin_defs x d y side ws :
  all_defs (twin_function x d y side ws) =
    all_defs (twin_function 0 d 0 side []).
Proof.
  unfold all_defs.
  cbn [twin_function twin_insts fn_params fn_blocks map flat_map
       b_phis b_insts app inst_temp_defs flight].
  rewrite mapped_empty by reflexivity. reflexivity.
Qed.

Lemma twin_sources md x d y side ws doms :
  let f := twin_function x d y side ws in
  let s := stage_sources md f doms in
  let fixed := stage_sources md (twin_function 0 d 0 side []) doms in
  s_once s = s_once fixed /\ s_renews s = s_renews fixed.
Proof.
  intros f s fixed.
  assert (NoJump : setjmp_func f = false).
  { unfold setjmp_func, f. destruct side.
    all: cbn [twin_function twin_insts fn_blocks b_insts existsb orb app flight second_check];
      induction ws; [reflexivity|exact IHws]. }
  unfold s, stage_sources. rewrite NoJump. cbn [s_once s_renews].
  unfold f, single_definitions. rewrite twin_defs.
  cbn [twin_function twin_insts fn_blocks b_insts flat_map app].
  rewrite mapped_empty by reflexivity. now destruct side.
Qed.



Definition justified_second d side :=
  match side with
  | None => True
  | Some b => half_known b 0 8 d 0 8 = true
  end.

(** ## From an addition to a distance

    The validator interprets the literal in the addition as
    a signed machine word. Every displacement we ask the
    emitter to encode fits in this range. *)

Lemma literal_delta d :
  -2^63 <= d < 2^63 -> signed_value L d = Some d.
Proof.
  intro Range.
  change (Some (if 2^63 <=? d mod 2^64 then d mod 2^64 - 2^64 else d mod 2^64) = Some d).
  destruct (Z_lt_ge_dec d 0).
  - assert (Roll : d mod 2^64 = d + 2^64).
    { symmetry. apply Z.mod_unique with (q := -1); [left|]; lia. }
    rewrite Roll, (proj2 (Z.leb_le (2^63) (d+2^64)) ltac:(lia)). f_equal. lia.
  - rewrite Z.mod_small by lia. now rewrite (proj2 (Z.leb_gt (2^63) d) ltac:(lia)).
Qed.

Lemma twin_distance md d b doms :
  -2147483648 <= d <= 2147483647 ->
  let s := stage_sources md (twin_function 0 d 0 (Some b) []) doms in
  pointer_distance (s_once s) (operand Derived) (operand Base) = Some d.
Proof.
  intros Fits s.
  assert (Range : offset_interval (s_once s) (Const d) L = Some (d,d)).
  { unfold offset_interval. cbn [oi]. now rewrite literal_delta by lia. }
  assert (Chain : guard_chain (s_once s) (operand Derived) =
    [(operand Derived,(0,0)); (operand Base,(d,d))]).
  { change ((operand Derived,(0,0)) ::
      match offset_interval (s_once s) (Const d) L with
      | Some (lo,hi) => [(operand Base,(lo,hi))]
      | None => []
      end = [(operand Derived,(0,0)); (operand Base,(d,d))]).
    now rewrite Range. }
  unfold pointer_distance. rewrite Chain.
  cbn [operand first_some exact_base]. rewrite !Z.eqb_refl.
  change (Some (d - 0) = Some d). now rewrite Z.sub_0_r.
Qed.

(** ## Recovering the missing bound

    The validator looks up the first check as a source of
    bounds information. If the second test omits either
    bound, acceptance forces the corresponding arithmetic
    test to succeed. *)

Lemma second_needs_prior md x d y b ws doms rest live out :
  -2147483648 <= d <= 2147483647 ->
  let s := stage_sources md (twin_function x d y (Some b) ws) doms in
  checked_inst_rest s (second_check (Some b)) rest live = Some out ->
  half_known b 0 8 d 0 8 = true.
Proof.
  intros Fits s. destruct (twin_sources md x d y (Some b) ws doms) as [Defs Sources].
  fold s in Defs, Sources.
  cbn [second_check checked_inst_rest]. rewrite Sources, Defs.
  change (lookup (TAtom "chk0")
    (s_renews (stage_sources md (twin_function 0 d 0 (Some b) []) doms)))
    with (Some (TAtom "p",0,8,1)).
  pose proof (twin_distance md d b doms Fits) as Dist.
  cbn beta iota. cbn [operand] in Dist. rewrite Dist.
  destruct (half_known b 0 8 d 0 8); [reflexivity|discriminate].
Qed.


Theorem twin_justified x d y side ws :
  -2147483648 <= d <= 2147483647 ->
  valid (twin_module x d y side ws) = Some true -> justified_second d side.
Proof.
  destruct side as [b|]; [|intros; exact I].
  intros Fits Valid.
  destruct (validated_sources _ (twin_function x d y (Some b) ws)
    Valid eq_refl (or_introl eq_refl)) as (doms & Pass).
  unfold evidence_pass in Pass.
  cbn [twin_function fn_blocks fold_left b_insts] in Pass.
  destruct (checked_insts _ _ _ _) as [out|] eqn:Walk; [|discriminate].
  set (md := twin_module x d y (Some b) ws).
  set (s := stage_sources md (twin_function x d y (Some b) ws) doms).
  set (rest := twin_store (Derived,y) :: map twin_store ws).
  set (live := [mkFact (TAtom "chk0") (operand Base) 0 8 Write 1]).
  change (checked_insts s (S (S (S (List.length rest)))) (second_check (Some b) :: rest) live =
          Some out) in Walk.
  cbn [checked_insts] in Walk.
  destruct (checked_inst_rest _ _ _ _) as [next|] eqn:Test; [|discriminate].
  exact (second_needs_prior md x d y b ws doms rest live next Fits Test).
Qed.
