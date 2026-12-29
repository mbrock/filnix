(** The thunk reserves space for stack arguments after the [[getter]]
    returns. The saved arguments remain in the frame above that space. *)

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

Definition fetch j r := ins "mov" "q" [Layout.mem (-32 - 8*j) "rbp";reg r].
Section Reload.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).
Let s := call_machine c.

Definition cell v top j z := let p := get_reg S64 RBP v - 32 - 8*j in
  -1 <= j <= stack_slack /\ 0 <= p /\ limit s - stack_slack <= p /\ top <= p /\ p+8 <= stack s /\
  accessible S64 p v = true /\ read_at S64 (bytes v) p = z.

Definition saved v top j zs := forall i z, nth_error zs i = Some z -> cell v top (j + Z.of_nat i) z.

Lemma fetch_word v top j z name r : cell v top j z -> spells name r ->
  moves a c lo l v [fetch j name] (set_reg S64 r z v).
Proof.
  unfold cell. set (p := get_reg S64 RBP v - 32 - 8*j). intros (J & Low & Floor & _ & High & Map & Value) Spell.
  assert (Addr : effective_address (mkAddress RBP (-32-8*j)) v = p).
  { change (wrap S64 (get_reg S64 RBP v + (-32-8*j)) = p).
    replace (get_reg S64 RBP v + (-32-8*j)) with p by (unfold p; lia).
    apply wrap_small. pose proof (get_reg_range S64 RSP s). unfold stack in *. lia. }
  unfold fetch. eapply decoded_move with (i:=ILoad S64 (mkAddress RBP (-32-8*j)) r); [auto| | |].
  - replace (-32-8*j) with (-(32+8*j)) by lia. apply decode_stack_load; [|exact Spell].
    apply fits_signed_iff. unfold stack_slack in J. change (-2147483648 <= -(32+8*j) < 2147483648). lia.
  - intros q n need Touch. cbn [attempted touches ordinary_footprint] in Touch.
    rewrite Addr in Touch. injection Touch as <- <- <-. left. change (operand_size S64) with 8. fold s. intuition lia.
  - intro h. cbn [Amd64Step.step]. now rewrite Addr,Map,Value.
Qed.

Lemma intact v t top : mapped t = mapped v -> get_reg S64 RBP t = get_reg S64 RBP v ->
  (forall x, top <= x -> bytes t x = bytes v x) -> forall j z, cell v top j z -> cell t top j z.
Proof.
  intros M BP B j z. unfold cell,accessible. rewrite BP,M. cbn zeta.
  intros (J & Low & Floor & P & High & Map & Value). repeat split; try assumption; try lia.
  rewrite <- Value. apply read_at_agree. intros i I. apply B. lia.
Qed.

End Reload.

Lemma reserve_packet {rt code} (a : addresses rt code) c lo l v pop :
  0 <= pop <= stack_slack -> pop <= stack v ->
  trace a c lo l (reserve_stack pop) v (fun t => stack t = stack v - pop /\ bytes t = bytes v /\
    mapped t = mapped v /\ xmm_bits t = xmm_bits v /\ kept_regs v t [RSP]).
Proof.
  intros Room Fits. unfold reserve_stack. destruct (pop >? 0) eqn:P; [apply Z.gtb_lt in P|].
  - assert (Disp : fits_signed S32 pop = true).
    { apply fits_signed_iff. change (-2147483648 <= pop < 2147483648). unfold stack_slack in Room. lia. }
    assert (Decode : audit_decode (ins "sub" "q" [imm pop;reg "rsp"]) =
      Some (Ordinary (IBinary BSub S64 (SImm pop) RSP))).
    { lazy -[fits_signed]. now rewrite Disp. }
    split.
    + exists (Basic (Ordinary (IBinary BSub S64 (SImm pop) RSP))). split.
      * change (file_decode code (ins "sub" "q" [imm pop;reg "rsp"])) with
          (option_map Basic (audit_decode (ins "sub" "q" [imm pop;reg "rsp"]))). now rewrite Decode.
      * intros p n r T. rewrite file_attempted_basic in T. discriminate.
    + intros h pc. unfold file_step. cbn [app ins local_call extra_decode helper_form is_ret].
      rewrite (audit_decode_sound rt h _ _ v Decode).
      cbn [imm reg audit_step Amd64Step.step binary_writes advance_file next_pc resume_pc option_map].
      eexists. split; [reflexivity|]. split.
      * unfold stack in *. rewrite get_reg_set_flags,get_set_reg_same by lia. cbn [binary_value].
        pose proof (get_reg_range S64 RSP v). cbn [source_value].
        rewrite wrap_wrap,(wrap_small S64 pop) by lia. now rewrite wrap_small by lia.
      * split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros r Other. rewrite get_reg_set_flags.
        apply get_set_reg_other. intro E. apply Other. now left.
  - rewrite Z.gtb_ltb,Z.ltb_ge in P. assert (pop = 0) by lia. subst pop. rewrite Z.sub_0_r. repeat split.
Qed.

Definition reload_lines ws g := let ls := fst (fst (typed_locations ws Plan.Registers)) in
  let slots := saved_words ws 0 in reserve_stack (reservation ws) ++ adapter_stack slots ls g ++
  adapter_registers slots ls g ++ [ins "mov" "q" [reg "rbx";reg "rdi"];ins "mov" "q" [Layout.mem saved_object "rbp";reg "rsi"]].
