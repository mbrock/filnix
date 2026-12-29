(** The thunk reads one saved word for an integer and two for a
    pointer. In the thread buffer each argument occupies one cell,
    regardless of its class. We track the two indices separately. *)

From Stdlib Require Import String List ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics Validate.
From Backend Require Import Asm Plan Layout EmitInst EmitThunk Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64Procedure Amd64File Located Gimso SelectRep SelectFile SelectSpill SelectPacket
  Amd64Step Amd64AuditDecode SelectMoves SelectInline SelectStubReload SelectGenericSend SelectThunkCell SelectGenericSetup.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition send args i j := saved_generic (Abi.thunk_cells (map Validate.arg_class args) i j).

Section Packet.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).
Let s := call_machine c.
Hypothesis Space : inline_space c.

Lemma advance R v i j k src x data aux args xs zs (zero : bool) :
  let next := j + (if zero then 1 else 2) in
  backed c v -> get_reg S64 RBX v = tls s -> 0 <= i -> i + Z.of_nat (length (Arg k src::args)) <= 32 ->
  describes R k x data aux -> cell c v 0 j data -> (if zero then aux = 0 else cell c v 0 (j+1) aux) ->
  saved c v 0 next zs ->
  send (Arg k src::args) i j = (copy_half i j false false ++ copy_half i (j+1) true zero) ++ send args (i+1) next ->
  (forall t, backed c t -> get_reg S64 RBX t = tls s -> 0 <= i+1 -> i+1 + Z.of_nat (length args) <= 32 ->
    saved c t 0 next zs -> trace a c lo l (send args (i+1) next) t
      (fun w => preserved c (i+1) t w /\ packet_at c R w (i+1) args xs)) ->
  trace a c lo l (send (Arg k src::args) i j) v (fun t => preserved c i v t /\ packet_at c R t i (Arg k src::args) (x::xs)).
Proof.
  intros next Back Base Low High Desc Data Aux Rest Code Tail. cbn [length] in High. rewrite Nat2Z.inj_succ in High.
  rewrite Code. eapply trace_app; [exact (pair a c lo l Space v i j zero data aux Back Base ltac:(lia) Data Aux)|].
  intros w [First Cell]. pose proof First as [[M G] Same].
  assert (Saved : saved c w 0 next zs).
  { intros n z At. eapply stack_cell; [exact Space|exact M|apply G; discriminate| |exact (Rest n z At)].
    intros p Out. apply Same. intros q sh Range. unfold cc,cc_at,offset,thread_cc_inline_buffer,thread_cc_inline_aux_buffer in *.
    unfold s in Out. destruct sh; lia. }
  rewrite <- (app_nil_r (send args (i+1) next)). eapply trace_app.
  { apply Tail; [unfold backed; now rewrite M|now rewrite G by discriminate|lia|lia|exact Saved]. }
  intros t [Kept Packet]. split.
  - destruct Kept as [[Map Reg] Bytes]. split.
    + split; [now rewrite Map|]. intros. now rewrite Reg,G by assumption.
    + intros p Out. rewrite Bytes; [now apply Same|intros; apply Out; lia].
  - split; [exists data,aux; split; [eapply earlier; [lia|exact Kept|exact Cell]|exact Desc]|exact Packet].
Qed.

Theorem transfer rc parent u e R args xs zs : packed rc parent u e R args xs zs ->
  forall v i j, backed c v -> get_reg S64 RBX v = tls s -> 0 <= i -> i + Z.of_nat (length args) <= 32 ->
    saved c v 0 j zs -> trace a c lo l (send args i j) v (fun t => preserved c i v t /\ packet_at c R t i args xs).
Proof.
  intro Packed. induction Packed; intros v i j Back Base Low High Saved.
  - repeat split; intros; reflexivity.
  - assert (Inline : (i <? inline_cells) = true) by (apply Z.ltb_lt; unfold inline_cells; cbn [length] in High; lia).
    apply (advance _ _ _ _ _ _ _ (wrap (SelectMoves.width half) x) 0 _ _ zs true Back Base Low High).
    + destruct half; repeat split; apply wrap_wrap.
    + specialize (Saved O _ eq_refl). now rewrite Z.add_0_r in Saved.
    + reflexivity.
    + intros n z At. specialize (Saved (S n) z At). rewrite Nat2Z.inj_succ in Saved.
      replace (j+1+Z.of_nat n) with (j+Z.succ (Z.of_nat n)) by lia. exact Saved.
    + destruct half; cbn [send map Validate.arg_class Abi.thunk_cells saved_generic flat_map saved_generic_cell saved_operand]; now rewrite Inline.
    + intros. now apply IHPacked.
  - assert (Inline : (i <? inline_cells) = true) by (apply Z.ltb_lt; unfold inline_cells; cbn [length] in High; lia).
    apply (advance _ _ _ _ _ _ _ (wrap S64 x) lw _ _ zs false Back Base Low High).
    + exact (conj eq_refl H2).
    + specialize (Saved O _ eq_refl). now rewrite Z.add_0_r in Saved.
    + exact (Saved (S O) _ eq_refl).
    + intros n z At. specialize (Saved (S (S n)) z At). rewrite !Nat2Z.inj_succ in Saved.
      replace (j+2+Z.of_nat n) with (j+Z.succ (Z.succ (Z.of_nat n))) by lia. exact Saved.
    + cbn [send map Validate.arg_class Abi.thunk_cells saved_generic flat_map saved_generic_cell saved_operand]. now rewrite Inline.
    + intros. now apply IHPacked.
Qed.
(** The thunk recovers the object from the word immediately above
    the saved arguments. No buffer write can change that word. *)
Definition setup args := send args 0 0 ++ [ins "mov" "q" [reg "rbx";reg "rdi"]] ++
  [fetch (-1) "rsi"] ++ [ins "mov" "l" [imm (8 * Z.of_nat (length args));reg "edx"]].

Lemma setup_run rc parent u e R args xs zs v b : packed rc parent u e R args xs zs ->
  (length args <= 32)%nat -> backed c v -> get_reg S64 RBX v = tls s ->
  saved c v 0 0 zs -> cell c v 0 (-1) b ->
  trace a c lo l (setup args) v (fun t => prepared s v t b args /\ packet_at c R t 0 args xs).
Proof.
  intros Packed Len Back BX Saved Obj. unfold setup. eapply trace_app.
  { exact (transfer _ _ _ _ _ _ _ _ Packed v 0 0 Back BX ltac:(lia) ltac:(lia) Saved). }
  intros q [[[Map Reg] Bytes] Packet].
  assert (Same : forall x, ~ cc s x -> bytes q x = bytes v x).
  { intros x Out. apply Bytes. intros j sh J. fold s. unfold cc,cc_at,offset,thread_cc_inline_buffer,thread_cc_inline_aux_buffer in *.
    destruct sh; lia. }
  set (t := set_reg S64 RDI (tls s) q). set (w := set_reg S64 RSI b t).
  assert (Word : cell c t 0 (-1) b).
  { eapply stack_cell; [exact Space|exact Map|exact (Reg RBP ltac:(discriminate) ltac:(discriminate) ltac:(discriminate))|exact Same|exact Obj]. }
  assert (Small : wrap S64 b = b).
  { destruct Obj as (_ & _ & _ & _ & _ & _ & Read). rewrite <- Read. apply wrap_small,read_at_range. }
  eapply trace_app with (mid:=eq t).
  { eapply trace_move; [|reflexivity]. eapply decoded_move with (i:=IMov S64 (SReg RBX) RDI); [auto|reflexivity|intros; discriminate|].
    intro h. cbn [Amd64Step.step source_value]. now rewrite Reg,BX by discriminate. }
  intros z <-. eapply trace_app with (mid:=eq w).
  { eapply trace_move; [exact (fetch_word a c lo l t 0 (-1) b "rsi" RSI Word eq_refl)|reflexivity]. }
  intros z <-. set (sz := 8 * Z.of_nat (length args)).
  eapply trace_move; [exact (size_move a c lo l w sz ltac:(unfold sz; lia))|]. split.
  - split; [exact Map|]. split.
    + change (get_reg S64 RDI t = tls s). unfold t. rewrite get_set_reg_same by easy. apply wrap_small,get_reg_range.
    + split; [change (get_reg S64 RSI w = b); unfold w; now rewrite get_set_reg_same|]. split.
      * change (wrap S64 (wrap S32 sz) = sz). rewrite (wrap_small S32 sz ltac:(change (0 <= sz < 2^32); unfold sz; lia)).
        apply wrap_small. change (0 <= sz < 2^64). unfold sz; lia.
      * split; [exact Same|]. intros r InR. destruct InR as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];
          unfold w,t; rewrite !get_set_reg_other by discriminate; apply Reg; discriminate.
  - eapply move_packet with (u:=q) (c:=c); [reflexivity|intros; reflexivity|lia|lia|exact Packet].
Qed.
End Packet.
