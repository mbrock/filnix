(** A call into another file first enters a thunk. The thunk saves
    the caller's frame pointer and two registers before it reserves
    space for the arguments and the function object. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Syntax Memory.
From Backend Require Import Asm Plan Layout Regs EmitObject EmitThunk Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditEffect
  Amd64AuditRegisters Amd64AuditTransfer Amd64AllocatedHome Amd64StaticUsesLines Amd64File Amd64AuditDecodeProof
  Located Gimso SelectRep SelectFile SelectFragment SelectMoves SelectPacket SelectSpill SelectOutgoing SelectReservation
  SelectStack SelectWire SelectTransmit SelectReturn SelectStubSave SelectStubReload.
From Backend Require SelectThunkExit.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition pushed v p z := set_reg S64 RSP p (set_bytes (write_at S64 (bytes v) p z) v).

Lemma push {rt code} (a : addresses rt code) c lo l v name r p z :
  let s := call_machine c in file_decode code (ins "push" "q" [reg name]) = Some (Extra (PushReg r)) ->
  stack v = p+8 -> get_reg S64 r v = z -> 0 <= p -> limit s - stack_slack <= p -> p+8 <= stack s ->
  accessible S64 p v = true -> moves a c lo l v [ins "push" "q" [reg name]] (pushed v p z).
Proof.
  intros s Decode SP Val Low Floor High Map.
  assert (Addr : wrap S64 (stack v - 8) = p).
  { rewrite SP,Z.add_simpl_r. apply wrap_small. pose proof (get_reg_range S64 RSP s). unfold stack in *. lia. }
  exists "push",(Some "q"),[reg name]. split; [reflexivity|]. split.
  - exists (Extra (PushReg r)). split; [exact Decode|]. intros q n need Touch.
    change (Some (wrap S64 (stack v - 8),8,Write) = Some (q,n,need)) in Touch.
    rewrite Addr in Touch. injection Touch as <- <- <-. left. left. fold s. intuition lia.
  - intros h pc. unfold ins in Decode. rewrite (extra_decoded a h pc _ _ _ Decode).
    cbn [extra_step]. fold (stack v). now rewrite Addr,Map,<- Val.
Qed.

Definition start_lines alloc :=
  [ins "push" "q" [reg "rbp"]] ++ [ins "mov" "q" [reg "rsp"; reg "rbp"]] ++
  [ins "push" "q" [reg "rbx"]] ++ [ins "push" "q" [reg "r12"]] ++
  [ins "sub" "q" [imm alloc;reg "rsp"]] ++ mixed_thunk_thread Plan.Registers.

Theorem start {rt code} (a : addresses rt code) c lo l entry alloc :
  let s := call_machine c in let sp := stack entry in
  0 < alloc <= stack_slack -> 0 <= sp-24-alloc -> limit s - stack_slack <= sp-24-alloc -> sp <= stack s ->
  (forall p, sp-24 <= p <= sp -> accessible S64 p entry = true) ->
  trace a c lo l (start_lines alloc) entry (fun v =>
    SelectThunkExit.saved_words entry v /\ stack v = sp-24-alloc /\ mapped v = mapped entry /\
    (forall p, p < sp-24 \/ sp <= p -> bytes v p = bytes entry p) /\
    get_reg S64 RBX v = get_reg S64 RDI entry /\ xmm_bits v = xmm_bits entry /\ kept_regs entry v [RSP;RBP;RBX]).
Proof.
  intros s sp Room Low Floor High Map.
  assert (Range : sp < size_modulus S64) by apply get_reg_range.
  set (v1 := pushed entry (sp-8) (get_reg S64 RBP entry)).
  set (v2 := set_reg S64 RBP (get_reg S64 RSP v1) v1).
  set (v3 := pushed v2 (sp-16) (get_reg S64 RBX entry)).
  set (v4 := pushed v3 (sp-24) (get_reg S64 R12 entry)).
  assert (SP1 : stack v1 = sp-8) by (unfold v1,pushed,stack; rewrite get_set_reg_same by easy; apply wrap_small; lia).
  assert (SP3 : stack v3 = sp-16) by (unfold v3,pushed,stack; rewrite get_set_reg_same by easy; apply wrap_small; lia).
  assert (SP4 : stack v4 = sp-24) by (unfold v4,pushed,stack; rewrite get_set_reg_same by easy; apply wrap_small; lia).
  assert (BP : get_reg S64 RBP v4 = sp-8).
  { change (get_reg S64 RBP v2 = sp-8). unfold v2. rewrite get_set_reg_same by easy.
    rewrite wrap_small by apply get_reg_range. exact SP1. }
  pose proof (reserve_packet a c lo l v4 alloc ltac:(lia) ltac:(lia)) as Reserve.
  unfold reserve_stack in Reserve. rewrite (proj2 (Z.gtb_lt _ _) (proj1 Room)) in Reserve.
  unfold start_lines.
  eapply trace_app with (mid:=fun v => v = v1).
  { assert (Addr : wrap S64 (sp-8) = sp-8) by (apply wrap_small; lia).
    split.
    - exists (Basic Push). split; [reflexivity|]. intros q n need Touch.
      change (Some (wrap S64 (sp-8),8,Write) = Some (q,n,need)) in Touch.
      rewrite Addr in Touch. injection Touch as <- <- <-. left. left. fold s. intuition lia.
    - intros h pc. exists v1. split; [|reflexivity]. unfold file_step. cbn [ins local_call extra_decode helper_form is_ret].
      rewrite (audit_decode_sound rt h (ins "push" "q" [reg "rbp"]) Push entry eq_refl).
      cbn [audit_step]. fold (stack entry). fold sp. now rewrite Addr,Map by lia. }
  intros t ->. eapply trace_app with (mid:=fun v => v = v2).
  { eapply trace_move with (v:=v2); [eapply decoded_move; [auto|reflexivity|intros; discriminate|reflexivity]|reflexivity]. }
  intros t ->. eapply trace_app with (mid:=fun v => v = v3).
  { eapply trace_move with (v:=v3); [eapply push with (r:=RBX); [reflexivity|change (stack v1 = sp-16+8); lia|reflexivity|lia|fold s; lia|fold s; lia|apply Map; lia]|reflexivity]. }
  intros t ->. eapply trace_app with (mid:=fun v => v = v4).
  { eapply trace_move with (v:=v4); [eapply push with (r:=R12); [reflexivity|lia|reflexivity|lia|fold s; lia|fold s; lia|apply Map; lia]|reflexivity]. }
  intros t ->. eapply trace_app; [exact Reserve|]. intros u (SP & Bytes & M & Xmm & G).
  eapply trace_move with (v:=set_reg S64 RBX (get_reg S64 RDI u) u);
    [eapply decoded_move; [auto|reflexivity|intros; discriminate|reflexivity]|].
  split.
  - unfold SelectThunkExit.saved_words. fold sp. split.
    + change (get_reg S64 RBP u = sp-8). rewrite G by (simpl; intuition discriminate). exact BP.
    + split; [intros p P; unfold accessible; cbn [mapped set_reg]; rewrite M; apply Map; exact P|].
      cbn [bytes set_reg]. rewrite Bytes. unfold v4,v3,v2,v1,pushed. cbn [bytes set_reg set_bytes].
      repeat split; repeat rewrite read_write_at_apart by (cbn; lia); rewrite ?read_write_at_same; try reflexivity; apply wrap_small,get_reg_range.
  - split; [change (stack u = sp-24-alloc); lia|]. split; [exact M|]. split.
    + intros p P. change (bytes u p = bytes entry p). rewrite Bytes. unfold v4,v3,v2,v1,pushed. cbn [bytes set_reg set_bytes].
      unfold write_at. repeat rewrite write_bytes_outside by (cbn; lia). reflexivity.
    + split.
      * rewrite get_set_reg_same by easy. rewrite wrap_small by apply get_reg_range. rewrite G by (simpl; intuition discriminate). reflexivity.
      * split; [exact Xmm|]. intros r Other. rewrite get_set_reg_other,G by (simpl in *; intuition congruence).
        destruct r; simpl in Other; intuition congruence.
Qed.
