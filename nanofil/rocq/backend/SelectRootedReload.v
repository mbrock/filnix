(** A call to the collector can overwrite the registers that held a
    pointer. The processor reloads the destination and its [[aux]]
    array, then subtracts the start of the object from the field
    address to find the corresponding shadow word. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs EmitInst Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt
  Amd64AuditDecode Amd64AuditEffect Amd64File Located SelectRep SelectFile SelectFragment
  SelectMoves SelectSpill SelectCarry Gimso.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Reload.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).

Lemma trace_prefix u lines v tail post : moves a c lo l u lines v ->
  trace a c lo l tail v post -> trace a c lo l (lines ++ tail) u post.
Proof.
  intros (op & suf & args & -> & Allow & Step) Next. split; [exact Allow|].
  intros h pc. exists v. split; [apply Step|exact Next].
Qed.

Definition reloaded u x base arr lw addr t :=
  bytes t = bytes u /\ mapped t = mapped u /\
  (forall r, r <> RAX -> r <> RCX -> r <> RDX -> r <> R8 -> r <> RSI -> r <> R9 -> regs t r = regs u r) /\
  get_reg S64 RAX t = x /\ get_reg S64 RDX t = arr /\ get_reg S64 R8 t = wrap S64 (x-base) /\
  get_reg S64 RSI t = lw /\ get_reg S64 R9 t = addr.

Lemma reload_constant rc block index n p s u d aux x :
  within c s -> get_reg S64 RBP u = stack s - 8 ->
  slot (rc_cx rc) (KLower (KTmp p)) = Some d -> slot_ok rc s u d ->
  slot (rc_cx rc) KAux = Some aux -> slot_ok rc s u aux ->
  moves a c lo l u (rload rc (Tmp p) L "a") (set_reg S64 RAX x u) ->
  wrap S64 x = x ->
  trace a c lo l (rpointer_store_effect rc block index (Const n) (Tmp p) RootedReload) u
    (reloaded u x (contents s u d) (contents s u aux) 0 (wrap S64 n)).
Proof.
  intros Bounds BP Lower Ok Slot Good Address Range.
  cbn [rpointer_store_effect]. unfold rflight_load. rewrite <- app_assoc.
  eapply trace_prefix; [exact Address|]. set (v := set_reg S64 RAX x u).
  unfold rlower_load,lower_load,slot_load,with_slot. rewrite Lower,Slot.
  pose proof (reload a c lo l s Bounds rc v d false "rcx" "ecx" RCX
    (slot_still _ _ u v _ eq_refl Ok) BP eq_refl eq_refl) as Low.
  eapply trace_prefix; [exact Low|].
  set (w := set_reg S64 RCX (wrap (width false) (contents s v d)) v).
  pose proof (reload a c lo l s Bounds rc w aux false "rdx" "edx" RDX
    (slot_still _ _ u w _ eq_refl Good) BP eq_refl eq_refl) as Array.
  eapply trace_prefix; [exact Array|].
  set (t := set_reg S64 RDX (wrap (width false) (contents s w aux)) w).
  split.
  - exists (Basic (Ordinary (IMov S64 (SReg RAX) R8))). split; [reflexivity|].
    intros y z r Touch. rewrite file_attempted_basic in Touch. discriminate.
  - intros h pc. set (i := set_reg S64 R8 (get_reg S64 RAX t) t). exists i. split; [reflexivity|].
    split.
    + exists (Basic (Ordinary (IBinary BSub S64 (SReg RCX) R8))). split; [reflexivity|].
      intros y z r Touch. rewrite file_attempted_basic in Touch. discriminate.
    + intros h' pc'. set (left := get_reg S64 R8 i). set (right := get_reg S64 RCX i).
      set (j := set_flags h' (binary_flags BSub S64 left right) (set_reg S64 R8 (wrap S64 (left-right)) i)).
      exists j. split; [reflexivity|]. rewrite app_nil_l.
      eapply trace_prefix; [exact (immediate a c lo l j "mov" "q" "rsi" false 0 RSI (or_introl eq_refl) eq_refl)|].
      eapply trace_move; [exact (constant a c lo l _ n false "r9" "r9d" R9 eq_refl eq_refl)|].
      assert (X : get_reg S64 RAX t = x) by (change (get_reg S64 RAX v = x); unfold v; now rewrite get_set_reg_same by reflexivity).
      assert (I : left = x) by (unfold left,i; rewrite get_set_reg_same by reflexivity; now rewrite X,Range).
      assert (J : right = contents s u d).
      { change (get_reg S64 RCX w = contents s u d). unfold w. rewrite get_set_reg_same by reflexivity.
        change (wrap S64 (wrap S64 (contents s u d)) = contents s u d). rewrite wrap_wrap. apply wrap_small,read_at_range. }
      unfold reloaded. split; [reflexivity|]. split; [reflexivity|]. split.
      * intros r A B C D E F. unfold j,i,t,w,v. now rewrite !regs_set_reg_other,regs_set_flags,!regs_set_reg_other by assumption.
      * split; [exact X|]. split.
        -- change (get_reg S64 RDX t = contents s u aux). unfold t. rewrite get_set_reg_same by reflexivity.
           change (wrap S64 (wrap S64 (contents s u aux)) = contents s u aux). rewrite wrap_wrap. apply wrap_small,read_at_range.
        -- split; [|split; [reflexivity|rewrite get_set_reg_same by reflexivity; apply wrap_wrap]].
           change (get_reg S64 R8 j = wrap S64 (x-contents s u d)). unfold j. rewrite get_reg_set_flags,get_set_reg_same by reflexivity.
           now rewrite wrap_wrap,I,J.
Qed.
End Reload.
