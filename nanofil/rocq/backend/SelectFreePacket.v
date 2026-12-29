(** The library must receive the same pointer the caller passed to
    free. We check its address in RDX and its [[lower]] in RCX before
    the call pushes a return address. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Procedure
  Amd64AllocatedHome Amd64StaticUsesLines Located SelectRep SelectStack SelectPacket SelectRuntime SelectRetained
  SelectImportFrame SelectThunkExit SelectFree.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma free_packet w K m ro rc s before e src xs zs u ge :
  packed rc s before e (home_lower w K m ro u) [Arg P src] xs zs ->
  (forall r, In r (firstn (List.length zs) bank) -> get_reg S64 (snd r) u = get_reg S64 (snd r) (place bank zs before)) ->
  exists p, map_option (arg_x ge e) [Arg P src] = Some [WPtr p] /\
    reg64_at u RDX = ptr_addr p /\ home_lower w K m ro u (reg64_at u RCX) (ptr_cap p).
Proof.
  intros Given Regs. pose proof (packed_values _ _ _ _ _ _ _ _ ge Given) as Args.
  inversion Given; subst; [destruct half; discriminate|].
  match goal with H : packed _ _ _ _ _ [] _ _ |- _ => inversion H; subst end.
  pose proof (Regs ("d",RDX) (or_introl eq_refl)) as D.
  pose proof (Regs ("c",RCX) (or_intror (or_introl eq_refl))) as C.
  cbn [place bank snd] in D,C. rewrite get_set_reg_other,get_set_reg_same,wrap_wrap in D by easy.
  rewrite get_set_reg_same in C by easy. exists (mkPtr (wrap S64 x) cap). split; [exact Args|].
  split; [exact D|]. unfold reg64_at. rewrite C. match goal with H : wrap S64 lw = lw |- _ => now rewrite H end.
Qed.

Lemma before_push entry u k : 8 <= stack u -> stack u + 32 + 24 = stack entry ->
  thunk_saves entry (push_address u k) -> thunk_saves entry u.
Proof.
  intros Space Size Saves. split.
  - refine (saved_after _ _ u Saves eq_refl _). intros x Range. split; [|reflexivity].
    unfold push_address. cbn [bytes set_reg set_bytes]. unfold write_at. rewrite write_bytes_outside; [reflexivity|].
    replace (wrap S64 (stack u-8)) with (stack u-8).
    + cbn. lia.
    + symmetry. apply wrap_small. pose proof (get_reg_range S64 RSP u). fold (stack u) in H. lia.
  - split; [lia|]. intros r R. specialize (proj2 (proj2 Saves) r R) as Eq.
    destruct R as [<-|[<-|[<-|[]]]]; exact Eq.
Qed.
