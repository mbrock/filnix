(** The collector reads a row of words just above the frame link.
    We bound the whole row, including the slots that no temporary
    uses, by counting the bytes the allocator reserves for it. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Maps.
From Nanofil Require Validate.
From Backend Require Import Plan Layout Regs Amd64Layout Amd64Lowering Amd64Survives Amd64StaticUsesLines
  Amd64Machine Amd64Word Amd64Memory Amd64Step SelectTerms SelectRep SelectRuntime SelectMap SelectMapOrigin SelectMapOuter.
From Backend Require RegsProof SelectRoots SelectTrace.
Local Open Scope Z_scope.

Lemma row_bounds md f pl rc :
  let p := entry_plan f pl in let base := cx_base (rc_cx rc) in
  Validate.valid md = Some true -> In (IFunc f) md ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl ->
  allocated_context (Abi.module_symbols md) f pl = Some rc ->
  16 + 8 * SelectRoots.count p <= base <= depth rc /\ base mod 8 = 0.
Proof.
  intros p base Valid Fn Lower Context.
  assert (Sized : locals_sized p).
  { pose proof (validated_locals _ _ _ _ Valid Fn Lower) as Locals.
    unfold p,entry_plan,share_param_lowers. destruct (shared_flights _); exact Locals. }
  destruct (SelectRoots.root_prefix _ _ _ Lower) as (pre & post & Roots & Len & _).
  fold p in Roots,Len.
  assert (Count : SelectRoots.count p <= Zlength (fr_roots (pl_frame p))) by
    (rewrite <- Len,Roots,!Zlength_correct,length_app; lia).
  unfold base,depth. unfold allocated_context in Context. destruct (number_func_blocks _ _) as [[[tm cm] names] total].
  destruct (function_registers _ _ _ _ _) as [rm|]; [|discriminate]. injection Context as <-.
  cbn [rc_cx]. fold p. unfold build_rctx. cbn zeta.
  assert (Empty : bounded_by nm_empty 0) by (intros n off Find; rewrite nm_find_empty in Find; discriminate).
  match goal with |- context [fold_left plain_slot ?ks _] =>
    pose proof (plain_slots_bounded ks nm_empty nm_empty 0
      ltac:(intros x size H; unfold rplain_keys in H; apply filter_In in H; exact (Sized x size (proj1 H)))
      ltac:(lia) eq_refl Empty) as Plain end.
  destruct (fold_left plain_slot _ _) as [[slots locals] used]. destruct Plain as [Nonneg [Align _]].
  rewrite RegsProof.place_callee_saves_spec. set (bytes := used + _). set (b := bytes + _ + _).
  destruct (fold_left (lower_slot _) _ _) as [tab idx]. cbn [rc_cx cx_base cx_size].
  split.
  - split; [unfold b,bytes,eight,sixteen; lia|apply RegsProof.round16_ge].
  - unfold b,bytes,eight,sixteen.
    match goal with |- (used + 8 * ?a + 16 + 8 * ?n) mod 8 = 0 =>
      replace (used + 8*a + 16 + 8*n) with (used + (a+2+n)*8) by ring end.
    now rewrite Z.mod_add by lia.
Qed.

(** A caller can push arguments below its own frame before it calls
    another function. The map remains valid from any stack pointer
    between the bottom of the loan and the start of that frame. *)
Theorem linked_row w md c v f pl rc s floor o :
  let base := call_machine c in let sy := Abi.module_symbols md in
  Validate.valid md = Some true -> In (IFunc f) md ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  ready w md c -> backed c v -> loaded w v o (entry_plan f pl) ->
  limit base - stack_slack <= floor <= at_slot s (depth rc) -> stack s <= stack base ->
  (stack base+8 <= tls base \/ tls base+thread_reserve <= floor) ->
  frame_map w v (tls base) floor (frame_link rc s) o /\ covered_row base v (frame_link rc s) o.
Proof.
  intros base sy Valid Fn Plan Ctx Ready Map Origin Range High Apart.
  destruct (row_bounds _ _ _ _ Valid Fn Plan Ctx) as [[Size Depth] _].
  destruct (SelectRoots.root_prefix _ _ _ Plan) as (pre & post & _ & Len & _). rewrite Zlength_correct in Len.
  split.
  2: { intros x At. left. left. destruct Origin as (_ & _ & _ & _ & Total & Sites & Locals).
       destruct At as [Header|(i & I & At)]; unfold frame_link,at_slot in *; [lia|].
       unfold ordinary in I. rewrite Total,Sites,Locals in I.
       change (0 <= i < SelectRoots.count (entry_plan f pl)) in I. lia. }
  pose proof (SelectTrace.stack_word _ _ _ _ (frame_link rc s) Ready Map) as P.
  pose proof (SelectTrace.stack_word _ _ _ _ (frame_link rc s+8) Ready Map) as Q.
  eapply loaded_frame; [exact Plan|exact Origin| |apply P|apply Q| |].
  all: unfold frame_link,at_slot,thread_reserve in *; fold base; try lia.
  - pose proof (proj2 (initial_cc _ _ _ Ready)) as Buffer.
    destruct Origin as (_ & _ & _ & _ & Total & Sites & Locals).
    split.
    + split; [lia|]. intros x X InBuffer. apply (proj2 (Buffer x InBuffer)). fold base. lia.
    + intros i I. unfold ordinary in I. rewrite Total,Sites,Locals in I.
      change (0 <= i < SelectRoots.count (entry_plan f pl)) in I.
      split; [lia|]. intros x X InBuffer. apply (proj2 (Buffer x InBuffer)). fold base. lia.
  - intros i I. apply (SelectTrace.stack_word _ _ _ _ _ Ready Map); fold base; lia.
Qed.
