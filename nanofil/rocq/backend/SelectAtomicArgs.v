(** The atomic store and compare-and-swap helpers take pointers in
    different registers. Each argument pairs an address with the
    [[lower]] from its stack slot, or with zero for a constant. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs EmitInst Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt
  Amd64AuditDecode Amd64AuditEffect Amd64File Located SelectRep SelectFile SelectFragment
  Amd64AllocatedHome SelectMoves SelectSpill SelectCarry SelectRootedReload Gimso.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Inductive argument := StoreValue | Expected | Replacement.
Definition arg_regs role := match role with
  | StoreValue => ("c",RCX,"r8","r8d",R8)
  | Expected => ("r8",R8,"r9","r9d",R9)
  | Replacement => ("a",RAX,"rcx","ecx",RCX) end.

Lemma argument_moves {rt code} (a : addresses rt code) c lo l rc s u val lw addr role :
  let '(first,r,second,low,d) := arg_regs role in let v := set_reg S64 r addr u in
  within c s -> get_reg S64 RBP u = stack s - 8 -> source_at rc s u val lw addr ->
  moves a c lo l u (rload rc val L first) v /\
  moves a c lo l v (rlower_load rc val second) (set_reg S64 d lw v) /\
  wrap S64 lw = lw /\ wrap S64 addr = addr.
Proof.
  remember (arg_regs role) as regs eqn:Roles. destruct regs as [[[[first r] second] low] d].
  intros v Bounds BP Src. destruct val as [n|n|]; [| |contradiction].
  2: { destruct Src as [-> ->]. destruct role; injection Roles as -> -> -> -> ->.
       all: split; [eapply (constant a c lo l _ n false); reflexivity|split; [eapply (immediate a c lo l _ "mov" "q" _ false 0); auto|split; [reflexivity|apply wrap_wrap]]]. }
  destruct Src as (off & Lower & Ok & Low & Address).
  assert (Small : wrap S64 lw = lw) by (rewrite <- Low; apply wrap_small,read_at_range).
  assert (A : wrap S64 addr = addr).
  { destruct (nm_find n (rc_reg rc)); [destruct Address as [_ <-]; apply wrap_small,get_reg_range|
      destruct Address as (z & _ & _ & <-); apply wrap_small,read_at_range]. }
  split; [|split; [|auto]].
  - cbn [rload class_half]. destruct (nm_find n (rc_reg rc)) as [src|].
    + destruct Address as [_ E]. unfold v. rewrite <- E.
      eapply decoded_move with (i:=IMov S64 (SReg (home_register src)) r);
        [auto|destruct role; injection Roles as -> -> -> -> ->; destruct src; reflexivity|intros; discriminate|reflexivity].
    + destruct Address as (z & Slot & Good & Value). unfold with_slot. rewrite Slot.
      pose proof (reload a c lo l s Bounds rc u z false (reg64 first) (reg32 first) r Good BP
        ltac:(destruct role; injection Roles as -> -> -> -> ->; reflexivity)
        ltac:(destruct role; injection Roles as -> -> -> -> ->; reflexivity)) as Move.
      cbn [width] in Move. now rewrite Value,A in Move.
  - unfold rlower_load,lower_load,slot_load,with_slot. rewrite Lower.
    assert (BP' : get_reg S64 RBP v = stack s - 8) by
      (unfold v; destruct role; injection Roles as -> -> -> -> ->; exact BP).
    pose proof (reload a c lo l s Bounds rc v off false second low d (slot_still _ _ u v _ eq_refl Ok) BP'
      ltac:(destruct role; injection Roles as -> -> -> -> ->; reflexivity)
      ltac:(destruct role; injection Roles as -> -> -> -> ->; reflexivity)) as Move.
    change (contents s v off) with (contents s u off) in Move. cbn [width] in Move. now rewrite Low,Small in Move.
Qed.
