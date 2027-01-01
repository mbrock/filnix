(** An integer argument of class W can arrive with arbitrary high bits.
    The checker compares every other argument at full width. We follow
    the source through the moves, including a possible stop in RAX. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Frame Amd64Step
  Amd64Asm Amd64Flow Amd64AuditDecode Amd64AllocatedHome Amd64File Amd64Xmm Located
  SelectRep SelectInstall SelectHomes SelectSlotInputs SelectSlotMoves SelectParamWords SelectParamOwner.
From Backend Require SelectImageLoad SelectMixedBank.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition view k x := match k with W => full_source x | _ => x end.
Definition effect im out h k x := view k (physical out h) = view k x /\
  forall g, g <> h -> physical out g = physical im g.

Lemma scratch im out h k x t : effect (put_reg im RAX t) out h k x -> effect im out h k x.
Proof.
  intros [At Keep]. split; [exact At|]. intros g N. rewrite Keep by exact N.
  destruct g as [r| |]; try reflexivity. destruct r; reflexivity.
Qed.

Local Lemma register_effect im h k x y : view k y = view k x ->
  effect im (put_reg im (home_register h) y) (HReg h) k x.
Proof.
  intro E. split; [cbn [physical registers put_reg]; now rewrite gpr_eqb_refl|].
  intros [r| |] N; try reflexivity. cbn [physical registers put_reg]. rewrite gpr_eqb_neq; [reflexivity|].
  destruct r,h; cbn [home_register]; congruence.
Qed.

Section Move.
Context (rc : rctx) (f : func) (names : list string).

Local Lemma spill a im out s r k x : dest rc a = match slot (rc_cx rc) a with
  | Some d => HSlot d | None => HSlot 0 end -> sized_register S64 (reg s) = Some r ->
  view k (source_reg im r) = view k x -> compute rc f names im (slot_store (rc_cx rc) s a) = Some out ->
  effect im out (dest rc a) k x.
Proof.
  unfold slot_store,with_slot. destruct (slot _ _) as [d|]; [|discriminate]. intros -> R E Run.
  cbn [compute] in Run. destruct (transfer _ _ _ _ _) as [mid|] eqn:T; [|discriminate]. injection Run as <-.
  destruct (store _ _ _ _ _ _ _ T) as (q & Q & ->). rewrite R in Q. injection Q as <-.
  split; [cbn [physical slots put_slot]; now rewrite Z.eqb_refl|].
  intros [|e|] N; try reflexivity. cbn [physical slots put_slot]. destruct (Z.eqb_spec e d); congruence.
Qed.

Definition spelling s r := register s = Some (S64,r) /\ register (reg32_of_full s) = Some (S32,r).

Lemma receive a im out s r k x : spelling s r ->
  (forall n, a = KTmp n -> temp_is_w rc n = class_eqb k W) ->
  view k (source_reg im r) = view k x -> compute rc f names im (rstore_key rc s a) = Some out ->
  effect im out (dest rc a) k x.
Proof.
  intros [Full Half] Width E. assert (R : sized_register S64 (reg s) = Some r) by
    (unfold sized_register; cbn [reg]; now rewrite Full).
  destruct a; cbn [rstore_key].
  all: try solve [intro Run; eapply spill; [unfold dest; cbn [key_pm_loc]; destruct (slot _ _); reflexivity|exact R|exact E|exact Run]].
  unfold dest. cbn [key_pm_loc]. destruct (nm_find _ _) as [h|] eqn:H.
  - rewrite (Width _ eq_refl). set (half := class_eqb k W).
    assert (D : register (hreg_at h half) = Some (SelectImageLoad.size_of half,home_register h)) by (destruct h,half; reflexivity).
    assert (Step : forall mid, transfer rc f names im (ins "mov" (class_suffix half)
      [reg (if half then reg32_of_full s else s);reg (hreg_at h half)]) = Some mid ->
      mid = put_reg im (home_register h) (narrow (SelectImageLoad.size_of half) (source_reg im r))).
    { intros mid T. destruct half; lazy -[register hreg_at reg32_of_full move] in T; rewrite D in T;
        [rewrite Half in T|rewrite Full in T]; cbn [move SelectImageLoad.size_of] in T;
        destruct (_ && _ && _); now injection T || discriminate. }
    cbn [compute]. destruct (transfer _ _ _ _ _) as [mid|] eqn:T; [|discriminate].
    intro Run. injection Run as <-. rewrite (Step _ eq_refl). apply register_effect. unfold half. destruct k; exact E.
  - intro Run. assert (D : dest rc (KTmp n) = match slot (rc_cx rc) (KTmp n) with
      | Some d => HSlot d | None => HSlot 0 end) by (unfold dest; cbn [key_pm_loc]; rewrite H; destruct (slot _ _); reflexivity).
    pose proof (spill _ _ _ _ _ _ _ D R E Run) as X. unfold dest in X. cbn [key_pm_loc] in X. now rewrite H in X.
Qed.

Local Lemma load im mid half i dst r : register dst = Some (SelectImageLoad.size_of half,r) ->
  transfer rc f names im (ins "mov" (class_suffix half) [mem (sixteen + eight*i) "rbp";reg dst]) = Some mid ->
  mid = put_reg im r (narrow (SelectImageLoad.size_of half) (OldSlot (-(16+8*i)))).
Proof.
  intros D T. unfold sixteen,eight in T. destruct half; cbn [SelectImageLoad.size_of] in D;
    lazy -[fits_signed sized_source sized_register move Z.add Z.mul] in T;
    destruct (fits_signed _ _); try discriminate; unfold sized_register in T; rewrite D in T;
    cbn [move read_source size_eqb] in T; destruct (_ && _); try discriminate;
    destruct (stack_arg _ _); try discriminate; now injection T.
Qed.

Definition stack_value k i := let x := OldSlot (-(16+8*i)) in match k with Single => Low x | _ => x end.

Lemma stack_move a im out i k : ordinary k -> (forall n, a = KTmp n -> temp_is_w rc n = class_eqb k W) ->
  compute rc f names im (rincoming_word rc (LocStack i) (part k a)) = Some out ->
  effect im out (dest rc a) k (stack_value k i).
Proof.
  intros K Width. cbn [rincoming_word part]. destruct (class_half k) as [half|] eqn:Half; [|discriminate].
  assert (E : view k (narrow (SelectImageLoad.size_of half) (OldSlot (-(16+8*i)))) = view k (stack_value k i)) by
    (destruct k; try discriminate; injection Half as <-; reflexivity).
  destruct a; try match goal with |- context [nm_find ?n _] => destruct (nm_find n (rc_reg rc)) as [h|] eqn:H end.
  { rewrite (Width _ eq_refl). replace (half || class_eqb k W) with half by
      (destruct k; try discriminate; injection Half as <-; reflexivity).
    cbn [compute]. destruct (transfer _ _ _ _ _) as [mid|] eqn:T; [|discriminate]. intro Run. injection Run as <-.
    rewrite (load _ _ half i (hreg_at h half) (home_register h) ltac:(destruct h,half; reflexivity) T).
    unfold dest. cbn [key_pm_loc]. rewrite H. now apply register_effect. }
  all: cbn [compute]; destruct (transfer _ _ _ _ _) as [mid|] eqn:T; [|discriminate].
  all: rewrite (load _ _ half i (reg_name "a" half) RAX ltac:(destruct half; reflexivity) T); intro Run.
  all: eapply (scratch _ _ _ _ _ (narrow (SelectImageLoad.size_of half) (OldSlot (-(16+8*i)))));
    eapply (spill _ _ _ "rax" RAX); [|reflexivity|exact E|exact Run].
  all: unfold dest; cbn [key_pm_loc]; try rewrite H; destruct (slot _ _); reflexivity.
Qed.

Lemma xmm_move a im out x k : float_class k = true -> (exists i, 0 <= i < 8 /\ x = xmm_reg i) ->
  (forall n, a = KTmp n -> temp_is_w rc n = class_eqb k W) ->
  compute rc f names im (rincoming_word rc (LocXmm x) (part k a)) = Some out ->
  exists r, xmm_register x = Some r /\ effect im out (dest rc a) k (narrow (if class_eqb k Single then S32 else S64) (Lane r)).
Proof.
  intros K (i & Range & ->) Width. destruct (SelectMixedBank.xmm_name _ Range) as [r [R _]].
  cbn [part rincoming_word]. rewrite append. assert (Step : compute rc f names im (from_xmm k (xmm_reg i) "a") =
    Some (put_reg im RAX (narrow (if class_eqb k Single then S32 else S64) (Lane r)))).
  { destruct k; try discriminate; lazy -[xmm_register xmm_reg put_reg]; now rewrite R. }
  rewrite Step. intro Run. exists r. split; [exact R|].
  eapply (scratch _ _ _ _ _ (narrow (if class_eqb k Single then S32 else S64) (Lane r))).
  eapply (receive _ _ _ "rax" RAX); [now split|exact Width|reflexivity|exact Run].
Qed.
End Move.
