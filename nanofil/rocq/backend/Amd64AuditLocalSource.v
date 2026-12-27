(** The local audit starts with a machine address and
    finds the slot that contains the access. We follow
    this slot back through register allocation and frame
    planning to a declaration in the final IR. Its name
    and byte size come from that declaration. *)

From Stdlib Require Import List ZArith Bool.
From Nanofil Require Import Term Maps Syntax Cfg Dominance.
From Nanofil Require Validate.
From Backend Require Import Plan FrameSlots Abi Layout Regs RegsProof
  Amd64Lowering Amd64Survives Amd64NativeReuseSetup Amd64StaticUsesLines
  Amd64LocalAccessSource Amd64LocalAccessLayout Amd64LocalAccessPreserve
  Amd64AuditOperand Amd64AuditInterface Amd64AuditLocal.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Recovering the frame key

    Placing each key can add one object to the local table.
    When we find an object at the end of the pass, we can
    therefore point to the key that introduced it. *)

Local Lemma table_keys id obj keys slots tab used :
  let '(_,tab',_) := fold_left plain_slot keys (slots,tab,used) in
  nm_find id tab' = Some obj ->
  nm_find id tab = Some obj \/ In (KLocal id (ls_size obj)) keys.
Proof.
  revert slots tab used. induction keys as [|k keys IH]; intros slots tab used.
  - now left.
  - cbn [fold_left].
    destruct (plain_slot (slots,tab,used) k) as [[slots' tab'] used'] eqn:Place.
    specialize (IH slots' tab' used').
    destruct (fold_left plain_slot keys _) as [[ss tt] nn].
    intro Found. destruct (IH Found) as [First|Later]; [|right; now right].
    destruct k as [x | x | [| |] j | | | | x n | k | x | d];
      cbn [plain_slot] in Place; injection Place as <- <- <-; try now left.
    rewrite nm_find_add in First. destruct (name_eqb id x) eqn:Eq; [|now left].
    apply name_eqb_true in Eq. subst x. injection First as <-. right. now left.
Qed.

Local Lemma stack_key pl id obj :
  nm_find id (cx_locals (plan_ctx pl)) = Some obj ->
  In (KLocal id (ls_size obj)) (fr_plain (pl_frame pl)).
Proof.
  pose proof (table_keys id obj (fr_plain (pl_frame pl)) nm_empty nm_empty 0) as Source.
  unfold plan_ctx.
  destruct (fold_left plain_slot _ _) as [[slots tab] used].
  destruct (fold_left (lower_slot _) _ _). intro Found.
  destruct (Source Found) as [Empty|Here]; [|exact Here].
  now rewrite nm_find_empty in Empty.
Qed.

Local Lemma register_key pl names cm rm id obj :
  nm_find id (cx_locals (rc_cx (build_rctx pl names cm rm))) = Some obj ->
  In (KLocal id (ls_size obj)) (fr_plain (pl_frame pl)).
Proof.
  pose proof (table_keys id obj
    (rplain_keys (build_name_reg_map names O rm nm_empty) (pl_frame pl))
    nm_empty nm_empty 0) as Source.
  unfold build_rctx. destruct (fold_left plain_slot _ _) as [[slots tab] used].
  destruct (place_callee_saves _ _ _).
  destruct (fold_left (lower_slot _) _ _). intro Found.
  destruct (Source Found) as [Empty|Here]; [now rewrite nm_find_empty in Empty|].
  unfold rplain_keys in Here. now apply filter_In in Here as [Here _].
Qed.

(** ## The selected object

    Both ways of emitting a function preserve the keys for
    local objects. The validator also rules out negative
    sizes, which the frame layout proof needs to keep the
    objects separate. *)

Local Lemma chosen_context sy f pl rc :
  allocated_context sy f pl = Some rc -> context_selection sy f pl rc.
Proof.
  unfold allocated_context, context_selection.
  destruct (number_func_blocks _ _) as [[[tm cm] names] count].
  destruct (allocate_regs _ _ _ _) as [rm|] eqn:Chosen; [|discriminate].
  intro Done. injection Done as <-. now exists rm.
Qed.

Lemma selected_local_key sy f pl em id obj :
  selected_emitter sy f pl = Some em ->
  nm_find id (cx_locals (reuse_context em)) = Some obj ->
  In (KLocal id (ls_size obj)) (fr_plain (pl_frame pl)).
Proof.
  unfold selected_emitter. destruct (setjmp_func f).
  - intro Done. injection Done as <-. apply stack_key.
  - destruct (allocated_context _ _ _) as [rc|] eqn:Chosen; [|discriminate].
    intro Done. injection Done as <-.
    apply chosen_context in Chosen. unfold context_selection in Chosen.
    destruct (number_func_blocks _ _) as [[[tm cm] names] count].
    destruct Chosen as (rm & _ & Choice). rewrite Choice.
    intro Found. apply register_key in Found.
    unfold entry_plan, share_param_lowers in Found.
    destruct (shared_flights f); exact Found.
Qed.

Theorem selected_local_layout md sy f pl em :
  Validate.valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl -> selected_emitter sy f pl = Some em ->
  isolated_layout em.
Proof.
  intros Valid Here Lower. pose proof (validated_locals _ _ _ _ Valid Here Lower) as Sized.
  unfold selected_emitter. destruct (setjmp_func f).
  - intro Done. injection Done as <-. now apply stack_isolated_layout.
  - destruct (allocated_context _ _ _) as [rc|] eqn:Chosen; [|discriminate].
    intro Done. injection Done as <-.
    exact (selected_isolated_layout _ _ _ _ (chosen_context _ _ _ _ Chosen) Sized).
Qed.

Definition declared_local sy f a w p n alignment em id obj area offset :=
  (exists pl, lower_function sy f = Some pl /\ selected_emitter sy f pl = Some em /\
    function_interface sy f = Some (from_plan pl (reuse_context em)) /\
    bounds (from_plan pl (reuse_context em)) = a) /\
  nm_find id (cx_locals (reuse_context em)) = Some obj /\
  In (id,ls_size obj) (local_objects f) /\
  p = local_base w obj area + offset /\
  0 <= offset /\ 0 < n /\ offset + n <= ls_size obj /\
  0 < alignment /\ p mod alignment = 0 /\
  (area = Amd64LocalAccess.LocalShadow -> n = 8 /\ offset mod 8 = 0).

Theorem local_grant_source sy f a w p n alignment :
  local_grant sy f a w p n alignment ->
  exists em id obj area offset, declared_local sy f a w p n alignment em id obj area offset.
Proof.
  intros (spec & Interface & Bounds & id & obj & area & offset & Found & _ & Access).
  pose proof Interface as Choice. unfold function_interface in Choice.
  destruct (lower_function _ _) as [pl|] eqn:Lower; [|discriminate].
  destruct (pl_return pl); try discriminate.
  destruct (selected_emitter _ _ _) as [em|] eqn:Emit; [|discriminate].
  injection Choice as <-. exists em,id,obj,area,offset.
  split; [exists pl; auto|]. split; [exact Found|]. split; [|exact Access].
  apply (proj1 (local_key _ _ _ _ _ Lower)). exact (selected_local_key _ _ _ _ _ _ Emit Found).
Qed.
