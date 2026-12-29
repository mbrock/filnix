(** The caller reloads the thread and the function object after it
    writes the packet. Neither reload changes the packet, even when
    the caller passes no arguments. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64File
  Located Gimso SelectRep SelectFile SelectFragment SelectMoves SelectReturn SelectPacket SelectSpill SelectInline SelectGenericSend.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition setup rc args := flat_map (rgeneric_call_arg rc) (Abi.generic_args args) ++
  slot_load (rc_cx rc) KThread "rdi" ++ slot_load (rc_cx rc) KAux "rsi" ++
  [ins "mov" "l" [imm (8 * Z.of_nat (List.length args));reg "edx"]].

Definition prepared s u v b args := mapped v = mapped u /\ tls v = tls s /\ get_reg S64 RSI v = b /\
  get_reg S64 RDX v = 8 * Z.of_nat (@List.length arg args) /\
  (forall x, ~ cc s x -> bytes v x = bytes u x) /\
  (forall r, In r [RSP;RBP;RBX;R12;R13;R14;R15] -> get_reg S64 r v = get_reg S64 r u).

Lemma move_packet c c' R u v : tls (call_machine c') = tls (call_machine c) ->
  (forall x, cc (call_machine c) x -> bytes v x = bytes u x) ->
  forall args xs i, 0 <= i -> i + Z.of_nat (List.length args) <= 32 ->
    packet_at c R u i args xs -> packet_at c' R v i args xs.
Proof.
  intros TLS Same args. induction args as [|[k z] args IH]; intros [|x xs] i Low High Given; try contradiction; [exact I|].
  destruct Given as [(data & aux & [A B] & Desc) Rest]. cbn [List.length] in High. rewrite Nat2Z.inj_succ in High.
  split; [|apply IH; [lia|lia|exact Rest]]. exists data,aux. split; [|exact Desc]. unfold cell_at. rewrite TLS.
  split; [rewrite <- A|rewrite <- B]; apply read_at_agree; intros j J; change (0 <= j < 8) in J; apply Same;
    unfold cc,cc_at,offset,thread_cc_inline_buffer,thread_cc_inline_aux_buffer; lia.
Qed.

(** Both a thunk and a direct packet sender put the packet size in
    EDX. The move clears the upper half of the register. *)
Lemma size_move {rt code} (a : addresses rt code) c lo l w sz : 0 <= sz <= 256 ->
  moves a c lo l w [ins "mov" "l" [imm sz;reg "edx"]] (set_reg S32 RDX sz w).
Proof.
  intro Size. eapply decoded_move with (i:=IMov S32 (SImm sz) RDX); [auto| |intros; discriminate|].
  - assert (Fits : immediate_fits S32 sz = true).
    { unfold immediate_fits. apply Bool.andb_true_iff. rewrite Z.leb_le,Z.ltb_lt.
      change (-2147483648 <= sz < 4294967296). lia. }
    lazy -[immediate_fits]. now rewrite Fits.
  - intro h. cbn [Amd64Step.step source_value].
    now rewrite (wrap_small S32 sz ltac:(change (0 <= sz < 2^32); lia)).
Qed.

Lemma run_setup {rt code} (a : addresses rt code) c lo l rc u d off b e R args xs zs outer :
  let s := call_machine c in
  exit_area rc s u -> frame rc s u -> rc_framed rc = true -> within outer s -> tls s = tls (call_machine outer) ->
  inline_space outer -> backed outer u ->
  slot (rc_cx rc) KThread = Some d -> 8 <= d <= depth rc -> slot (rc_cx rc) KAux = Some off ->
  8 <= off <= depth rc -> contents s u off = b -> wrap S64 b = b ->
  packed rc s u e R args xs zs -> (List.length args <= 32)%nat ->
  trace a c lo l (setup rc args) u (fun v => prepared s u v b args /\ packet_at c R v 0 args xs).
Proof.
  intros s Area Frame Framed Bounds TLS Space Back Thread Range Aux Other Word Small Given Len.
  unfold setup. eapply trace_app; [exact (send_packet a c lo l rc u Area Frame Framed outer Bounds TLS Space Back e R args xs zs Given Len)|].
  intros v [Keep Packet]. destruct Keep as [[Map Reg] Bytes].
  assert (Same : forall x, ~ cc s x -> bytes v x = bytes u x).
  { intros x Away. apply Bytes. intros j shadow J. fold s. unfold cc,cc_at,offset,thread_cc_inline_buffer,thread_cc_inline_aux_buffer in *.
    destruct shadow; lia. }
  destruct (SelectGenericSend.intact c rc u Area outer Bounds TLS Space u v ltac:(repeat split; reflexivity) (conj Map Reg) Same) as [Slots _].
  assert (BP : get_reg S64 RBP v = stack s - 8) by (rewrite Reg by discriminate; exact (proj1 Frame)).
  assert (Size : 0 <= 8 * Z.of_nat (List.length args) <= 256) by lia.
  set (sz := 8 * Z.of_nat (List.length args)) in *.
  set (t := set_reg S64 RDI (tls s) v).
  set (w := set_reg S64 RSI b t).
  set (last := set_reg S32 RDX sz w).
  unfold slot_load,with_slot. rewrite Thread,Aux.
  eapply trace_app with (mid:=eq t).
  { eapply trace_move; [apply (read_saved a c lo l rc u Area v d "rdi" RDI (tls s) Range eq_refl BP Map)|reflexivity].
    rewrite Slots by assumption. destruct Frame as (_ & _ & _ & _ & Read). apply Read. right. right. left. now exists d. }
  intros z <-. eapply trace_app with (mid:=eq w).
  { eapply trace_move; [apply (read_saved a c lo l rc u Area t off "rsi" RSI b Other eq_refl BP Map)|reflexivity].
    change (contents s v off = b). now rewrite Slots. }
  intros z <-. eapply trace_move with (v:=last).
  { now apply size_move. }
  split.
  - split; [exact Map|]. split.
    + change (get_reg S64 RDI t = tls s). unfold t. rewrite get_set_reg_same by easy. apply wrap_small,get_reg_range.
    + split; [change (get_reg S64 RSI w = b); unfold w; now rewrite get_set_reg_same|]. split.
      * change (wrap S64 (wrap S32 sz) = sz). rewrite (wrap_small S32 sz ltac:(change (0 <= sz < 2^32); lia)).
        apply wrap_small. change (0 <= sz < 2^64). lia.
      * split; [exact Same|]. intros r InR. destruct InR as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];
          unfold last,w,t; rewrite !get_set_reg_other by discriminate; apply Reg; discriminate.
  - eapply move_packet with (u:=v) (c:=c); [reflexivity|intros; reflexivity|lia|lia|exact Packet].
Qed.
