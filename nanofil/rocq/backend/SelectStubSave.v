(** The thunk saves each argument before it calls the [[getter]].
    The saves grow downwards, away from both
    the incoming packet and the slot for the function object. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Syntax Memory.
From Backend Require Import Asm Plan Layout Regs EmitObject EmitThunk Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditEffect
  Amd64AuditRegisters Amd64AuditTransfer Amd64AllocatedHome Amd64StaticUsesLines Amd64File Amd64EmitStack
  Located Gimso SelectRep SelectFile SelectFragment SelectMoves SelectPacket SelectSpill SelectOutgoing SelectReservation
  Amd64AuditDecodeProof SelectStack SelectWire SelectTransmit.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition source top v loc z := match loc with
  | LocReg name => exists r, In (name,r) bank /\ get_reg S64 r v = z
  | LocStack i => let p := get_reg S64 RBP v + 16 + 8*i in
      0 <= i <= stack_slack /\ p+8 <= top /\ accessible S64 p v = true /\ read_at S64 (bytes v) p = z
  | _ => False end.

Section Save.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).
Let s := call_machine c.

Lemma fetch v loc z : source (stack s) v loc z -> limit s - stack_slack <= get_reg S64 RBP v ->
  moves a c lo l v (incoming_bits loc L) (set_reg S64 RAX z v).
Proof.
  destruct loc as [name|x|i]; cbn [source]; try contradiction.
  - intros (r & Lane & <-) _. destruct Lane as [H|[H|[H|[H|[]]]]]; injection H as <- <-;
      (eapply decoded_move; [auto|reflexivity|intros; discriminate|reflexivity]).
  - set (p := get_reg S64 RBP v + 16 + 8*i). intros (I & High & Map & Value) Floor.
    assert (Addr : effective_address (mkAddress RBP (16+8*i)) v = p).
    { change (wrap S64 (get_reg S64 RBP v + (16+8*i)) = p).
      replace (get_reg S64 RBP v + (16+8*i)) with p by (unfold p; lia).
      apply wrap_small. pose proof (get_reg_range S64 RSP s). pose proof (get_reg_range S64 RBP v).
      unfold stack,p in *. lia. }
    eapply decoded_move with (i:=ILoad S64 (mkAddress RBP (16+8*i)) RAX); [auto| | |].
    + unfold sixteen,eight. replace (16+8*i) with (-(-(16+8*i))) by lia.
      apply decode_stack_load; [|reflexivity]. apply fits_signed_iff. unfold stack_slack in I.
      change (-2147483648 <= -(-(16+8*i)) < 2147483648). lia.
    + intros q n need Touch. cbn [attempted touches ordinary_footprint] in Touch.
      rewrite Addr in Touch. injection Touch as <- <- <-. left. change (operand_size S64) with 8.
      pose proof (get_reg_range S64 RBP v). fold s. unfold p in *. intuition lia.
    + intro h. cbn [Amd64Step.step]. now rewrite Addr,Map,Value.
Qed.

Lemma store v j : let p := get_reg S64 RBP v - 32 - 8*j in
  0 <= j <= stack_slack -> 0 <= p -> limit s - stack_slack <= p -> p+8 <= stack s ->
  accessible S64 p v = true ->
  moves a c lo l v [ins "mov" "q" [reg "rax";Layout.mem (-32-8*j) "rbp"]]
    (set_bytes (write_at S64 (bytes v) p (get_reg S64 RAX v)) v).
Proof.
  intros p J Low Floor High Map.
  assert (Addr : effective_address (mkAddress RBP (-32-8*j)) v = p).
  { change (wrap S64 (get_reg S64 RBP v + (-32-8*j)) = p).
    replace (get_reg S64 RBP v + (-32-8*j)) with p by (unfold p; lia).
    apply wrap_small. pose proof (get_reg_range S64 RSP s). unfold stack in *. lia. }
  eapply decoded_move with (i:=IStore S64 RAX (mkAddress RBP (-32-8*j))); [auto| | |].
  - replace (-32-8*j) with (-(32+8*j)) by lia. apply decode_stack_store; [|reflexivity].
    apply fits_signed_iff. unfold stack_slack in J. change (-2147483648 <= -(32+8*j) < 2147483648). lia.
  - intros q n need Touch. cbn [attempted touches ordinary_footprint] in Touch.
    rewrite Addr in Touch. injection Touch as <- <- <-. left. change (operand_size S64) with 8. fold s. intuition lia.
  - intro h. cbn [Amd64Step.step]. now rewrite Addr,Map.
Qed.

Definition saved v t j zs := let bp := get_reg S64 RBP v in
  mapped t = mapped v /\ (forall r, r <> RAX -> get_reg S64 r t = get_reg S64 r v) /\
  (forall p, p < stack v \/ bp - 24 - 8*j <= p -> bytes t p = bytes v p) /\
  forall i z, nth_error zs i = Some z -> read_at S64 (bytes t) (bp - 32 - 8*(j+Z.of_nat i)) = z.

End Save.
