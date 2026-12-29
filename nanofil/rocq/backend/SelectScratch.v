(** Loading one operand must leave the other available. The compiler
    reserves two registers for this purpose. A shift puts its count in
    RCX, and a division puts its dividend in RAX and divisor in RCX.
    Neither move overwrites a temporary or its [[capability]]. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Asm
  Amd64Flow Amd64Procedure Amd64AllocatedHome Amd64StaticUsesLines Amd64File Located SelectRep
  SelectFile SelectMoves SelectLet SelectCompare SelectALU SelectSpill Amd64EmitStack SelectDriver.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma stage_operand {rt code} (a : addresses rt code) c lo l rc arg src half name r u :
  locate rc arg = Some src -> allowed rc c (lc_mem l) u (width half) src ->
  (name = "a" /\ r = RAX \/ name = "c" /\ r = RCX) ->
  moves a c lo l u (rload rc arg (int_class half) name) (set_reg S64 r (read_input (width half) src u) u).
Proof.
  intros E Access Scratch.
  assert (Full : spells (reg64 name) r) by (destruct Scratch as [[-> ->]|[-> ->]]; reflexivity).
  assert (Low : register (reg32 name) = Some (S32,r)) by (destruct Scratch as [[-> ->]|[-> ->]]; reflexivity).
  assert (Size : class_half (int_class half) = Some half) by (destruct half; reflexivity).
  unfold locate in E. unfold rload. rewrite Size. destruct arg as [n|i|]; try discriminate.
  - rewrite <- (input_range _ src u), <- zero_upper. destruct (nm_find n _) as [q|].
    + injection E as <-. rewrite input_range. eapply decoded_move with (i:=IMov (width half) (SReg (home_register q)) r);
        [auto|destruct Scratch as [[-> ->]|[-> ->]],half,q; reflexivity|intros; discriminate|reflexivity].
    + unfold with_slot. destruct (slot _ _) as [off|]; try discriminate. injection E as <-. rewrite input_range.
      destruct Access as [entry Access]. exact (read_slot a c lo l rc entry off half _ _ r u Access Full Low).
  - injection E as <-. exact (constant a c lo l u i half _ _ r Full Low).
Qed.

Lemma after_stage rc c m u z src r x : (r = RAX \/ r = RCX) -> allowed rc c m u z src ->
  allowed rc c m (set_reg S64 r x u) z src /\ read_input z src (set_reg S64 r x u) = read_input z src u.
Proof.
  intros Scratch Access. destruct src as [q|off|i]; cbn [allowed read_input]; try easy.
  - split; [easy|]. apply get_set_reg_other. destruct Scratch as [->| ->],q; discriminate.
  - assert (BP : get_reg S64 RBP (set_reg S64 r x u) = get_reg S64 RBP u)
      by (apply get_set_reg_other; destruct Scratch; congruence).
    split; [destruct Access as [entry Access]; exists entry; exact (slot_access_after rc c entry m u (set_reg S64 r x u) off z Read Access eq_refl eq_refl BP)|now rewrite BP].
Qed.

Lemma stage_form code rc arg half name :
  Forall (fun line => uninterrupted (outside_code code) line = true) (rload rc arg (int_class half) name).
Proof.
  unfold rload,load_const_reg,with_slot. destruct arg,half; cbn [class_half int_class]; repeat match goal with
    | |- context [if ?b then _ else _] => destruct b
    | |- context [match nm_find ?n ?m with _ => _ end] => destruct (nm_find n m)
    | |- context [match slot ?cx ?key with _ => _ end] => destruct (slot cx key)
    end; repeat constructor.
Qed.
