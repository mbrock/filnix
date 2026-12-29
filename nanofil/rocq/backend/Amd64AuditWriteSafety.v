(** The extra ordinary memory read in a pointer store
    tests the collector's marking flag. We recover the
    preceding symbol load and show that the four-byte
    flag lies outside every object. The indexed shadow
    write has its own proof about the paired stores. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile Amd64Word
  Amd64Memory Amd64Machine Amd64Step Amd64Flow Amd64Procedure Amd64LoopAttempt
  Amd64AuditWorld Amd64AuditDecode Amd64AuditEffect Amd64AuditPermit Amd64AuditCheck
  Amd64AuditInterface Amd64AuditSafety Amd64AuditShadowLayout Amd64AuditDerefSafety
  Amd64AuditWriteLayout Amd64AuditWritePermission Amd64AuditWriteRun.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The marking symbol

    A marking grant permits exactly one four-byte read.
    The symbol in the linkage gives its address. No
    write can rely on this grant. *)

Definition store_marking_grant a w rt code pc p n need alignment :=
  n = 4 /\ need = Read /\ alignment = 1 /\
  exists storage, store_layout a w storage /\ store_runtime a w storage rt /\
    marking_grant a w storage rt code pc p.

Lemma marking_outside_objects a w rt code pc p n need alignment b obj :
  store_marking_grant a w rt code pc p n need alignment ->
  object_region b (m_regions (objects w)) = Some obj ->
  p+n <= Values.addr b-16 \/ Z.max (Values.addr b) (r_end obj) <= p.
Proof.
  intros (-> & _ & _ & storage & _ & _ & _ & _ & Zone & _) Found.
  destruct Zone as (_ & _ & _ & _ & _ & Apart). exact (Apart _ _ Found).
Qed.

Lemma store_operand_sound sy f spec rt code pc w storage v op stack :
  function_interface sy f = Some spec -> well_placed (bounds spec) w ->
  store_layout (bounds spec) w storage -> store_runtime (bounds spec) w storage rt ->
  write_allowed (bounds spec) w storage rt code pc v op stack ->
  dereference_access sy f (bounds spec) w v op (store_marking_grant (bounds spec) w rt code pc).
Proof.
  intros Spec Layout Metadata Runtime [[_ Permit]|[_ [(-> & _)|[(-> & Mark)|(-> & _)]]]]
    addr n need Foot p; try discriminate Foot.
  - rewrite Foot in Permit. destruct Permit as (Allowed & Grant & _).
    pose proof (operand_positive _ _ _ _ Foot) as Width.
    destruct (in_address_space _ _ _ _ _ Layout Width Allowed) as [Lo Hi].
    split; [exact Width|]. split; [exact Lo|]. split; [exact Hi|]. split.
    + intros ->. exact (allowed_write_return _ _ _ _ Layout Allowed).
    + intro User. left. exact (argument_permission _ _ _ _ _ _ _ _ Spec (Grant User)).
  - unfold p. injection Foot as <- <- <-.
    unfold effective_address. cbn [address_base address_displacement].
    rewrite Z.add_0_r, wrap_small by apply get_reg_range.
    pose proof Mark as (_ & _ & (Lo & Size & Hi & _) & _).
    split; [reflexivity|]. split; [exact Lo|]. split.
    + change (size_modulus S64) with (2^64). lia.
    + split; [discriminate|]. intro User. right. do 3 (split; [reflexivity|]).
      exists storage. exact (conj Metadata (conj Runtime Mark)).
Qed.
