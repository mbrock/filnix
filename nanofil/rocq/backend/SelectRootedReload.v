(** A call to the collector can overwrite the registers that held a
    pointer. The processor reloads the destination and its [[aux]]
    array, then subtracts the start of the object from the field
    address to find the corresponding shadow word. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs EmitInst Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt
  Amd64AuditDecode Amd64AuditEffect Amd64File Located SelectRep SelectFile SelectFragment
  Amd64AllocatedHome SelectMoves SelectSpill SelectCarry Gimso.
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

(** The collector can change a pointer's [[lower]] while the program
    waits. We read the new word from the frame, even when the address
    has stayed in a register throughout the call. *)
Definition source_at rc s u val lw addr := match val with
  | Const n => lw = 0 /\ addr = wrap S64 n
  | Tmp n => exists off, slot (rc_cx rc) (KLower (KTmp n)) = Some off /\
      slot_ok rc s u off /\ contents s u off = lw /\
      match nm_find n (rc_reg rc) with
      | Some r => hreg_callee_saved r = true /\ get_reg S64 (home_register r) u = addr
      | None => exists d, slot (rc_cx rc) (KTmp n) = Some d /\ slot_ok rc s u d /\ contents s u d = addr end
  | Global _ => False end.

Lemma source_moves rc s u val lw addr j : within c s -> get_reg S64 RBP u = stack s - 8 ->
  source_at rc s u val lw addr -> bytes j = bytes u -> mapped j = mapped u ->
  get_reg S64 RBP j = get_reg S64 RBP u ->
  (forall r, hreg_callee_saved r = true -> get_reg S64 (home_register r) j = get_reg S64 (home_register r) u) ->
  let k := set_reg S64 RSI lw j in
  moves a c lo l j (rlower_load rc val "rsi") k /\ moves a c lo l k (rload rc val L "r9") (set_reg S64 R9 addr k) /\
  wrap S64 lw = lw /\ wrap S64 addr = addr.
Proof.
  intros Bounds BP Src Bytes Map Frame Reg k. destruct val as [n|n|]; [| |contradiction].
  2: { destruct Src as [-> ->]. split; [exact (immediate a c lo l j "mov" "q" "rsi" false 0 RSI (or_introl eq_refl) eq_refl)|].
       split; [exact (constant a c lo l _ n false "r9" "r9d" R9 eq_refl eq_refl)|]. split; [reflexivity|apply wrap_wrap]. }
  destruct Src as (off & Lower & Ok & Low & Address).
  assert (Read : forall v d, bytes v = bytes u -> contents s v d = contents s u d) by (intros; unfold contents; congruence).
  assert (Small : wrap S64 lw = lw) by (rewrite <- Low; apply wrap_small,read_at_range).
  split.
  - unfold rlower_load,lower_load,slot_load,with_slot. rewrite Lower.
    pose proof (reload a c lo l s Bounds rc j off false "rsi" "esi" RSI (slot_still _ _ _ _ _ Map Ok)
      (eq_trans Frame BP) eq_refl eq_refl) as Move. cbn [width] in Move. now rewrite (Read _ _ Bytes),Low,Small in Move.
  - cbn [rload class_half]. destruct (nm_find n (rc_reg rc)) as [r|].
    + destruct Address as [Saved Value]. assert (V : get_reg S64 (home_register r) k = addr).
      { rewrite <- Value,<- (Reg r Saved). destruct r; reflexivity. }
      assert (A : wrap S64 addr = addr) by (rewrite <- Value; unfold get_reg; apply wrap_wrap).
      split; [|auto]. eapply decoded_move with (i:=IMov S64 (SReg (home_register r)) R9);
        [auto|destruct r; reflexivity|intros; discriminate|].
      intro h. rewrite <- V. reflexivity.
    + destruct Address as (d & Slot & Good & Value). unfold with_slot. rewrite Slot.
      assert (A : wrap S64 addr = addr) by (rewrite <- Value; apply wrap_small,read_at_range).
      split; [|auto]. pose proof (reload a c lo l s Bounds rc k d false "r9" "r9d" R9
        (slot_still _ _ u k _ Map Good) (eq_trans Frame BP) eq_refl eq_refl) as Move.
      cbn [width] in Move. now rewrite (Read k d Bytes),Value,A in Move.
Qed.

Lemma reload_pair rc block index val p s u d aux x lw addr :
  within c s -> get_reg S64 RBP u = stack s - 8 ->
  slot (rc_cx rc) (KLower (KTmp p)) = Some d -> slot_ok rc s u d ->
  slot (rc_cx rc) KAux = Some aux -> slot_ok rc s u aux ->
  moves a c lo l u (rload rc (Tmp p) L "a") (set_reg S64 RAX x u) ->
  wrap S64 x = x -> source_at rc s u val lw addr ->
  trace a c lo l (rpointer_store_effect rc block index val (Tmp p) RootedReload) u
    (reloaded u x (contents s u d) (contents s u aux) lw addr).
Proof.
  intros Bounds BP Lower Ok Slot Good Address Range Src.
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
      destruct (source_moves rc s u val lw addr j Bounds BP Src eq_refl eq_refl eq_refl
        ltac:(intros []; reflexivity || discriminate)) as (LowMove & AddrMove & L & A').
      eapply trace_prefix; [exact LowMove|]. eapply trace_move; [exact AddrMove|].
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
        -- split; [|split; [change (get_reg S64 RSI (set_reg S64 RSI lw j) = lw)|]; now rewrite get_set_reg_same by reflexivity].
           change (get_reg S64 R8 j = wrap S64 (x-contents s u d)). unfold j. rewrite get_reg_set_flags,get_set_reg_same by reflexivity.
           now rewrite wrap_wrap,I,J.
Qed.
End Reload.
