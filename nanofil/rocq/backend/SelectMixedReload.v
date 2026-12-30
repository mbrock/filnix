(** A [[getter]] may overwrite all the argument registers. The thunk
    reloads each argument from its own frame. It copies the extra
    words to a new packet before it fills both register banks. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Syntax Memory.
From Backend Require Import Asm Plan Layout Regs EmitObject EmitThunk Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditEffect
  Amd64AuditRegisters Amd64AuditTransfer Amd64AllocatedHome Amd64StaticUsesLines Amd64File Amd64EmitStack
  Located Gimso SelectRep SelectFile SelectFragment SelectMoves SelectPacket SelectSpill SelectOutgoing SelectReservation
  Amd64AuditDecodeProof SelectStack SelectWire SelectTransmit SelectStubReload SelectMixed SelectMixedWire SelectMixedSend.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma saved_supply {rt code} (a : addresses rt code) c lo l ws zs g t top :
  Forall2 fits_word ws zs -> forall j, saved c t top j zs -> supply a c lo l t top (Thunk g) j ws zs.
Proof.
  intro Fits. induction Fits as [|w z ws zs Fit Fits IH]; intros j All; [exact I|]. split.
  - intros v (M & B & G). apply (from_cell a c lo l _ _ _ _ _ top); [|exact Fit].
    pose proof (All 0%nat z eq_refl) as First. rewrite Z.add_0_r in First.
    eapply (intact c t v); [exact M|apply G; cbn; intuition discriminate|intros; apply B; auto|exact First].
  - apply IH. intros i x N. specialize (All (S i) x N). rewrite Nat2Z.inj_succ in All.
    replace (j+1+Z.of_nat i) with (j+Z.succ (Z.of_nat i)) by lia. exact All.
Qed.

Theorem reload {rt code} (a : addresses rt code) c lo l ws g zs v b entry alloc :
  let s := call_machine c in let pop := reservation ws in
  Forall2 fits_word ws zs ->
  8 + 8*Z.of_nat (List.length zs) <= alloc -> pop + alloc + 24 <= stack_slack ->
  stack entry <= stack s -> get_reg S64 RBP v = stack entry - 8 -> stack v + alloc + 24 = stack entry ->
  limit s - stack_slack <= stack v - pop -> 8 <= stack v - pop ->
  (forall p, stack v - pop <= p -> p+8 <= stack entry -> accessible S64 p v = true) ->
  get_reg S64 RBX v = tls s -> read_at S64 (bytes v) (get_reg S64 RBP v - 24) = b ->
  (forall i z, nth_error zs i = Some z -> read_at S64 (bytes v) (get_reg S64 RBP v - 32 - 8*Z.of_nat i) = z) ->
  trace a c lo l (reload_lines ws g) v (fun u => mapped u = mapped v /\
    (forall x, x < stack u \/ stack v <= x -> bytes u x = bytes v x) /\ kept_regs v u (RSP::caller_saved) /\
    get_reg S64 RSI u = b /\ get_reg S64 RDI u = tls s /\ stack u = stack v - pop /\
    forall k, let child := push_address u k in stack child + 8 + pop + alloc + 24 = stack entry /\
    packet ws zs child (stack child+8)).
Proof.
  intros s pop Types Space Room High BP Size Floor Enough Map TLS Object Words.
  destruct (wire_layout ws) as (_ & Lanes & _ & Pos & _). fold pop in Pos.
  destruct (thunk_lines g ws _ 0 Lanes) as [Stack Reg].
  unfold reload_lines. fold (locations ws) pop. rewrite Stack,Reg, (app_assoc (emit_args stack_lines _ _ _ _)).
  eapply trace_app; [apply reserve_packet; lia|]. intros t (SP & B & M & _ & G).
  assert (Base : get_reg S64 RBP t = get_reg S64 RBP v) by (apply G; cbn; intuition discriminate).
  assert (All : saved c t (stack v) 0 zs).
  { intros i z N. pose proof (Words i z N) as Word.
    assert (Idx : (i < List.length zs)%nat) by (apply nth_error_Some; congruence).
    unfold cell,accessible. rewrite Base,B,M,Z.add_0_l. fold s. cbn zeta.
    repeat split; try lia. apply Map; lia. }
  eapply trace_app.
  { apply (transmit a c lo l t (stack v) (Thunk g) ws zs); fold s pop; try lia; try exact Types;
      [|now apply saved_supply].
    intros p L H. unfold accessible. rewrite M. apply Map; lia. }
  intros q (M' & G' & B' & Values).
  assert (Thread : get_reg S64 RBX q = tls s).
  { rewrite G',G by (cbn; intuition discriminate). exact TLS. }
  set (z := set_reg S64 RDI (tls s) q).
  assert (Move : moves a c lo l q [ins "mov" "q" [reg "rbx";reg "rdi"]] z).
  { eapply decoded_move with (i:=IMov S64 (SReg RBX) RDI); [auto|reflexivity|intros; discriminate|].
    intro h. cbn [Amd64Step.step source_value]. now rewrite Thread. }
  assert (Obj : cell c z (stack v) (-1) b).
  { eapply (intact c v z).
    - exact (eq_trans M' M).
    - change (get_reg S64 RBP q = get_reg S64 RBP v). rewrite G' by (cbn; intuition discriminate). exact Base.
    - intros x X. change (bytes q x = bytes v x). now rewrite B',B by auto.
    - unfold cell. fold s. replace (get_reg S64 RBP v - 32 - 8 * -1) with (get_reg S64 RBP v - 24) by lia.
      cbn zeta. repeat split; try assumption; try lia. apply Map; lia. }
  destruct Move as (op & suf & args & Eq & Safe & Step). injection Eq as <- <- <-.
  split; [exact Safe|]. intros h pc. exists z. split; [apply Step|].
  eapply trace_move; [exact (fetch_word a c lo l z (stack v) (-1) b "rsi" RSI Obj eq_refl)|].
  set (u := set_reg S64 RSI b z).
  assert (StackU : stack u = stack t).
  { change (get_reg S64 RSP q = stack t). now rewrite G' by (cbn; intuition discriminate). }
  assert (Bytes : bytes u = bytes q) by reflexivity.
  split; [exact (eq_trans M' M)|]. split.
  - intros x X. rewrite Bytes,B' by (rewrite StackU in X; exact X). now rewrite B.
  - split.
    + intros r Away. unfold u,z. rewrite !get_set_reg_other,G',G; clear -Away; cbn in Away |- *; intuition congruence.
    + split; [unfold u; rewrite get_set_reg_same by reflexivity; apply wrap_small; rewrite <- Object; apply read_at_range|].
      split; [unfold u,z; rewrite get_set_reg_other,get_set_reg_same by (discriminate || reflexivity); apply wrap_small,get_reg_range|].
      split; [lia|]. intro k. rewrite pushed_stack by lia. split; [lia|].
      replace (stack u - 8 + 8) with (stack t) by lia. eapply packet_change; [exact Values| |reflexivity|].
      * intros r [<-|[<-|[<-|[<-|[]]]]]; reflexivity.
      * intros x X _. unfold push_address. cbn [bytes set_reg set_bytes]. unfold write_at. rewrite write_bytes_outside.
        -- now rewrite Bytes.
        -- change (Z.of_nat (size_bytes S64)) with 8. rewrite wrap_small; [lia|].
           pose proof (get_reg_range S64 RSP u). fold (stack u) in H. lia.
Qed.
