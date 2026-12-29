(** The thunk reloads each saved word from its stack and writes it
    into the thread's inline buffer. For an integer it writes zero
    directly into the [[lower]] array without reading another word. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitObject EmitThunk Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode
  Amd64AuditEffect Amd64AuditDecodeProof Amd64AllocatedHome Amd64StaticUsesLines Amd64File
  Located Gimso SelectRep SelectFile SelectFragment SelectMoves SelectSpill SelectInline SelectStubReload SelectGenericSend.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition store_line shadow i (zero : bool) :=
  ins "mov" "q" [if zero then imm 0 else reg "rax"; Layout.mem (offset shadow i) "rbx"].

Section Buffer.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).
Let s := call_machine c.
Hypothesis Space : inline_space c.

Lemma store v shadow i zero : backed c v -> get_reg S64 RBX v = tls s -> 0 <= i < 32 ->
  moves a c lo l v [store_line shadow i zero]
    (set_bytes (write_at S64 (bytes v) (tls s + offset shadow i) (if zero then 0 else get_reg S64 RAX v)) v).
Proof.
  intros Back Base Index. unfold store_line.
  destruct (inline_word c v shadow i Space Back Index) as (Low & High & Map & _).
  fold s in Low,High,Map. set (p := tls s + offset shadow i) in *.
  assert (Fits : fits_signed S32 (offset shadow i) = true).
  { apply fits_signed_iff. change (-2147483648 <= offset shadow i < 2147483648).
    unfold offset,thread_cc_inline_buffer,thread_cc_inline_aux_buffer. destruct shadow; lia. }
  assert (Addr : effective_address (mkAddress RBX (offset shadow i)) v = p).
  { change (wrap S64 (get_reg S64 RBX v + offset shadow i) = p). rewrite Base. apply wrap_small. lia. }
  assert (Own : FileCall.owned c (lc_mem l) v p 8 Write).
  { do 6 right. split; [reflexivity|]. exists i. split; [exact Index|]. unfold p,s,offset. destruct shadow; [right|left]; ring. }
  destruct zero.
  - assert (Decode : audit_decode (ins "mov" "q" [imm 0;Layout.mem (offset shadow i) "rbx"]) =
      Some (Immediate S64 0 (mkAddress RBX (offset shadow i)))) by (lazy -[fits_signed offset]; now rewrite Fits).
    eexists _,_,_. split; [reflexivity|]. split.
    + exists (Basic (Immediate S64 0 (mkAddress RBX (offset shadow i)))). split.
      * unfold file_decode. exact (f_equal (option_map Basic) Decode).
      * intros x n need Touch. rewrite file_attempted_basic in Touch.
        change (Some (effective_address (mkAddress RBX (offset shadow i)) v,8,Write) = Some (x,n,need)) in Touch.
        rewrite Addr in Touch. injection Touch as <- <- <-. now left.
    + intros h pc. unfold file_step. cbn [local_call helper_form is_ret extra_decode].
      rewrite (audit_decode_sound _ _ _ _ _ Decode). cbn [audit_step]. now rewrite Addr,Map.
  - eapply decoded_move with (i:=IStore S64 RAX (mkAddress RBX (offset shadow i))); [auto| | |].
    + lazy -[fits_signed offset]. now rewrite Fits.
    + intros x n need Touch. cbn [attempted touches ordinary_footprint] in Touch.
      rewrite Addr in Touch. injection Touch as <- <- <-. exact Own.
    + intro h. cbn [Amd64Step.step]. now rewrite Addr,Map.
Qed.

(** A write to the inline buffer cannot disturb a saved argument,
    because the caller lends disjoint words for the stack and buffer. *)
Lemma stack_cell v t top j z : mapped t = mapped v -> get_reg S64 RBP t = get_reg S64 RBP v ->
  (forall x, ~ cc s x -> bytes t x = bytes v x) -> cell c v top j z -> cell c t top j z.
Proof.
  intros Map BP Same. unfold cell,accessible. rewrite BP,Map. cbn zeta.
  intros (Bound & Low & Floor & Top & High & Access & Read). repeat split; try assumption; try lia.
  rewrite <- Read. apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Same. intro In.
  apply (proj2 (proj2 Space _ In)). lia.
Qed.

Definition copy_half i j shadow (zero : bool) :=
  (if zero then [] else [fetch j "rax"]) ++ [store_line shadow i zero].

Lemma copy v i j shadow (zero : bool) z : backed c v -> get_reg S64 RBX v = tls s -> 0 <= i < 32 ->
  (if zero then z = 0 else cell c v 0 j z) ->
  trace a c lo l (copy_half i j shadow zero) v (fun t =>
    mapped t = mapped v /\ (forall r, r <> RAX -> get_reg S64 r t = get_reg S64 r v) /\
    bytes t = write_at S64 (bytes v) (tls s + offset shadow i) z /\
    read_at S64 (bytes t) (tls s + offset shadow i) = z).
Proof.
  intros Back Base Index Given. unfold copy_half. destruct zero.
  - subst z. eapply trace_move; [exact (store _ _ _ true Back Base Index)|].
    split; [reflexivity|]. split; [intros; reflexivity|]. split; [reflexivity|]. rewrite bytes_set_bytes,read_write_at_same. reflexivity.
  - set (u := set_reg S64 RAX z v). eapply trace_app with (mid:=eq u).
    { eapply trace_move; [exact (fetch_word a c lo l v 0 j z "rax" RAX Given eq_refl)|reflexivity]. }
    intros t <-. eapply trace_move; [exact (store u shadow i false Back Base Index)|].
    assert (Fits : wrap S64 z = z).
    { destruct Given as (_ & _ & _ & _ & _ & _ & Read). rewrite <- Read. apply wrap_small,read_at_range. }
    split; [reflexivity|]. split; [intros; now apply get_set_reg_other|].
    unfold u. rewrite bytes_set_bytes,get_set_reg_same,Fits by reflexivity. split; [reflexivity|]. now rewrite read_write_at_same.
Qed.

Lemma pair v i j (zero : bool) data aux : backed c v -> get_reg S64 RBX v = tls s -> 0 <= i < 32 ->
  cell c v 0 j data -> (if zero then aux = 0 else cell c v 0 (j+1) aux) ->
  trace a c lo l (copy_half i j false false ++ copy_half i (j+1) true zero) v (fun t =>
    preserved c i v t /\ cell_at s t i data aux).
Proof.
  intros Back Base Index Data Aux. eapply trace_app; [exact (copy v i j false false data Back Base Index Data)|].
  intros w (M & G & B & Value).
  assert (Next : if zero then aux = 0 else cell c w 0 (j+1) aux).
  { destruct zero; [exact Aux|]. refine (stack_cell v w 0 (j+1) aux M (G RBP ltac:(discriminate)) _ Aux).
    intros x Out. rewrite B. apply write_bytes_outside. change (Z.of_nat (size_bytes S64)) with 8.
    unfold cc,cc_at,offset,thread_cc_inline_buffer in Out |- *. lia. }
  rewrite <- (app_nil_r (copy_half i (j+1) true zero)). eapply trace_app.
  { apply (copy w i (j+1) true zero aux); [unfold backed; now rewrite M|now rewrite G by discriminate|exact Index|exact Next]. }
  intros t (Map & Reg & Bytes & Lower). split.
  - split.
    + split; [now rewrite Map|]. intros. now rewrite Reg,G by assumption.
    + intros x Out. rewrite Bytes,B. unfold write_at. rewrite write_bytes_outside by (apply (Out i true); lia).
      apply write_bytes_outside, (Out i false). lia.
  - split; [|exact Lower]. rewrite Bytes,read_write_at_apart; [exact Value|].
    change (Z.of_nat (size_bytes S64)) with 8. unfold offset,thread_cc_inline_buffer,thread_cc_inline_aux_buffer. lia.
Qed.
End Buffer.
