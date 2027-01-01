(** The emitter keeps a select separate even when a branch compares
    its result. We recover the source instruction from the exact plan
    that contributed the item to the file. *)
From Stdlib Require Import List Bool.
From Nanofil Require Import Syntax.
From Backend Require Import Plan Fuse Regs Gimso SelectDriver Amd64Compiled.
From Backend Require SelectChoice SelectOrigin SelectObligations.

Lemma separate k : simple_int_op Select k = false.
Proof. destruct k; reflexivity. Qed.

Theorem enumerated md os x n eb off idx d k args :
  validated md -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> action x = Instruction n eb off (EPlain idx (PInst (FPlain (Let d k Select args)))) ->
  SelectChoice.family x = true.
Proof.
  intros V Built Member Act.
  apply (SelectObligations.enumerated Built) in Member as
    (i & f & pl & rc & code & a & At & _ & Lower & Context & _ & _ & -> & Need).
  cbn [action] in Act. subst a.
  destruct Need as [Eq|[[_ Eq]|(j & block & Block & [[_ Eq]|[(pos & op & Op & Eq)|Eq]])]]; try discriminate.
  injection Eq as <- <- <- <-.
  destruct (SelectOrigin.select_source _ _ _ _ _ _ _ _ Lower (nth_error_In _ _ Block) (nth_error_In _ _ Op))
    as (b & B & I).
  exact (SelectChoice.complete _ _ _ _ _ _ _ _ _ V (nth_error_In _ _ At) Lower Context B I).
Qed.
