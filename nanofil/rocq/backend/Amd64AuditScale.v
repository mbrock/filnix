(** A lookup in an array of machine words scales the
    index by eight. The optimizer can replace a signed
    product by a left shift. We prove that both paths
    leave the same address for the bounds check, even
    when the arithmetic wraps.

    This statement covers the two instructions after
    the array and index reach their registers. The
    subsequent check still has to authorize a load. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Layout Amd64Word Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64AuditDecode.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition scale_index (shift : bool) :=
  if shift then ins "shl" "q" [imm 3;reg "r11"]
  else ins "imul" "q" [imm 8;reg "r11";reg "r11"].

Definition add_index := ins "lea" "q" [OMemIndex (LInt 0) "r10" "r11";reg "rax"].

Example lookup_decoded :
  map audit_decode [scale_index true;scale_index false;add_index] =
    [Some (Ordinary (IShift true S64 3 R11));
     Some (Ordinary (IMulImm S64 8 R11 R11));
     Some (IndexedLea (mkAddress R10 0) R11 RAX)].
Proof. vm_compute. reflexivity. Qed.

(** ## The scaled index

    A negative index and its unsigned representation
    differ by a multiple of the word modulus. Scaling
    preserves this relation. *)

Local Lemma signed_product x :
  wrap S64 (signed_at S64 x * 8) = wrap S64 (8 * x).
Proof.
  assert (reduce : forall y, wrap S64 (wrap S64 y * 8) = wrap S64 (y * 8)).
  { intro y. unfold wrap. apply Z.mul_mod_idemp_l. pose proof (size_modulus_pos S64). lia. }
  rewrite <- (reduce (signed_at S64 x)), wrap_signed_at, reduce, Z.mul_comm. reflexivity.
Qed.

Lemma scale_step rt h shift s :
  exists u, procedure_step rt h (scale_index shift) s = Some (Continue None,u) /\
    get_reg S64 R11 u = wrap S64 (8 * get_reg S64 R11 s) /\
    bytes u = bytes s /\ mapped u = mapped s /\ x87 u = x87 s /\
    forall r, r <> R11 -> regs u r = regs s r.
Proof.
  destruct shift.
  - set (x := get_reg S64 R11 s). set (v := wrap S64 (Z.shiftl x 3)).
    exists (set_flags h (shift_flags true S64 x 3 v) (set_reg S64 R11 v s)).
    split; [reflexivity|]. split.
    + rewrite get_reg_set_flags, get_set_reg_same by reflexivity.
      unfold v. rewrite wrap_wrap, Z.shiftl_mul_pow2 by lia.
      rewrite Z.mul_comm. reflexivity.
    + repeat split. intros r Other. rewrite regs_set_flags, regs_set_reg_other by assumption.
      reflexivity.
  - set (x := get_reg S64 R11 s). set (v := signed_at S64 x * 8).
    exists (set_flags h (imul_flags S64 v) (set_reg S64 R11 v s)).
    split; [reflexivity|]. split.
    + rewrite get_reg_set_flags, get_set_reg_same by reflexivity. apply signed_product.
    + repeat split. intros r Other. rewrite regs_set_flags, regs_set_reg_other by assumption.
      reflexivity.
Qed.

(** ## The address at the check

    The second instruction adds the array base. Its
    destination is the accumulator, which the full
    bounds check compares with the capability. *)

Definition lookup_address s := wrap S64 (get_reg S64 R10 s + 8 * get_reg S64 R11 s).

Theorem lookup_steps rt h k shift s :
  exists u v,
    procedure_step rt h (scale_index shift) s = Some (Continue None,u) /\
    procedure_step rt k add_index u = Some (Continue None,v) /\
    get_reg S64 RAX v = lookup_address s /\
    bytes v = bytes s /\ mapped v = mapped s /\ x87 v = x87 s /\
    forall r, r <> R11 -> r <> RAX -> regs v r = regs s r.
Proof.
  destruct (scale_step rt h shift s) as (u & Step & Scale & Bytes & Mapped & Stack & Other).
  set (addr := indexed_target (mkAddress R10 0) R11 u).
  exists u, (set_reg S64 RAX addr u).
  split; [exact Step|]. split; [reflexivity|]. split.
  - rewrite get_set_reg_same by reflexivity.
    unfold addr, indexed_target, effective_address.
    cbn [address_base address_displacement].
    rewrite wrap_wrap, wrap_add_l, Z.add_0_r, Scale, wrap_add_r.
    unfold lookup_address, get_reg. now rewrite (Other R10) by discriminate.
  - split; [exact Bytes|]. split; [exact Mapped|]. split; [exact Stack|].
    intros r ScaleReg Dest. rewrite regs_set_reg_other by assumption. now apply Other.
Qed.
