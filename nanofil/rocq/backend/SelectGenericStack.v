(** The adapter must leave the caller's stack intact. We show that
    both return addresses and the saved value of RBX fit below the
    lowest slot the caller uses. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64ProcedureLoop Amd64AllocatedHome Amd64File Gimso SelectRep SelectStack
  SelectPacket SelectStubFrame SelectGenericSetup SelectGenericEntry SelectCall.
Import ListNotations.
Local Open Scope Z_scope.

Lemma before_body c s u v b args addr need h zs :
  let outer := call_machine c in let adapter := push_address v addr in
  let t := place bank zs (ready_bank c adapter need h) in
  prepared s u v b args -> tls s = tls outer -> 24 <= stack u ->
  mapped t = mapped u /\ stack t = stack u - 16 /\ tls t = tls s /\
  (forall x, (x < stack t \/ stack u <= x) -> ~ cc s x -> bytes t x = bytes u x) /\
  get_reg S64 RBP t = get_reg S64 RBP u /\ get_reg S64 RBX t = tls s /\
  read_at S64 (bytes t) (stack t) = get_reg S64 RBX u /\
  read_at S64 (bytes t) (stack t+8) = wrap S64 addr /\
  (forall r, In r callee_saved_hregs -> r <> HRbx -> get_reg S64 (home_register r) t = get_reg S64 (home_register r) u).
Proof.
  intros outer adapter t [Map [Thread [_ [_ [Bytes Reg]]]]] TLS Low.
  assert (SP : stack v = stack u) by (apply Reg; now left).
  assert (Top : stack adapter = stack u - 8) by (unfold adapter; rewrite pushed_stack; lia).
  pose proof (get_reg_range S64 RSP u) as Range. fold (stack u) in Range.
  destruct (placed (ready_bank c adapter need h) bank zs (incl_refl _)) as (B & M & G). fold t in B,M,G.
  assert (Stack : stack t = stack u - 16).
  { unfold stack at 1. rewrite G by (cbn; intuition discriminate).
    change (wrap S64 (wrap S64 (stack adapter - 8)) = stack u - 16).
    rewrite wrap_wrap,Top,wrap_small; [ring|lia]. }
  assert (Image : bytes t = write_at S64 (write_at S64 (bytes v) (stack u-8) addr) (stack u-16) (get_reg S64 RBX u)).
  { rewrite B. change (bytes (ready_bank c adapter need h)) with
      (write_at S64 (bytes adapter) (stack adapter-8) (get_reg S64 RBX v)).
    rewrite Top,Reg by (cbn; auto). replace (stack u-8-8) with (stack u-16) by ring.
    unfold adapter,push_address. cbn [bytes set_reg set_bytes]. rewrite SP,wrap_small; [reflexivity|lia]. }
  split; [now rewrite M|]. split; [exact Stack|]. split.
  - unfold tls at 1. rewrite G by (cbn; intuition discriminate). exact Thread.
  - split.
    + intros x Away Other. rewrite Image. unfold write_at. rewrite !write_bytes_outside by (cbn; lia). now apply Bytes.
    + split; [rewrite G by (cbn; intuition discriminate); apply (Reg RBP); cbn; auto|]. split.
      * rewrite G by (cbn; intuition discriminate). unfold ready_bank. rewrite get_set_reg_same by reflexivity.
        rewrite TLS. apply wrap_small,get_reg_range.
      * rewrite Image,Stack. rewrite read_write_at_same. split; [apply wrap_small,get_reg_range|]. split.
        -- rewrite read_write_at_apart by (cbn; lia). replace (stack u-16+8) with (stack u-8) by ring.
           apply read_write_at_same.
        -- intros r Hr Ne. rewrite G by (destruct r; cbn; intuition discriminate).
           destruct r; cbn in Hr; try contradiction; try (intuition discriminate);
             apply Reg; cbn; auto 8.
Qed.
