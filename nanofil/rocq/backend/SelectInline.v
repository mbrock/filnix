(** The caller stores each argument and its [[lower]] in separate
    arrays on the thread. The two arrays share a mapping, but a store
    to either one must leave the other array and the stack alone. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Syntax Memory.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditEffect
  Amd64AllocatedHome Amd64StaticUsesLines Amd64File Amd64EmitStack Located Gimso
  SelectRep SelectFile SelectFragment SelectMoves SelectSpill.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition offset (shadow : bool) i :=
  (if shadow then thread_cc_inline_aux_buffer else thread_cc_inline_buffer) + 8*i.

Lemma inline_word c v shadow i : inline_space c -> backed c v -> 0 <= i < 32 ->
  let s := call_machine c in let p := tls s + offset shadow i in
  0 <= p /\ p+8 <= size_modulus S64 /\ accessible S64 p v = true /\
  forall x, p <= x < p+8 -> cc s x /\ ~ (limit s - stack_slack <= x < stack s + 8).
Proof.
  intros [High Map] Back Index s p.
  assert (In : forall x, p <= x < p+8 -> cc s x).
  { unfold p,offset,cc,cc_at,thread_cc_inline_aux_buffer,thread_cc_inline_buffer. destruct shadow; lia. }
  assert (Bound : 0 <= p /\ p+8 <= size_modulus S64).
  { pose proof (get_reg_range S64 RDI s). fold s in High. unfold p,offset,tls,thread_cc_inline_aux_buffer,
      thread_cc_inline_buffer in *. destruct shadow; lia. }
  split; [tauto|]. split; [tauto|]. split.
  - unfold accessible. rewrite all_mapped_spec. intros j J. change (0 <= j < 8) in J.
    rewrite Back; [apply (proj1 (Map _ (In (p+j) ltac:(lia))))|right; right; apply In; lia].
  - intros x X. split; [now apply In|exact (proj2 (Map x (In x X)))].
Qed.

Definition put s v shadow i := set_bytes (write_at S64 (bytes v) (tls s + offset shadow i)
  (get_reg S64 (if shadow then RCX else RAX) v)) v.

Lemma write_inline {rt code} (a : addresses rt code) c lo l v (shadow : bool) i outer :
  tls (call_machine c) = tls (call_machine outer) -> inline_space outer -> backed outer v ->
  0 <= i < 32 -> get_reg S64 RDX v = tls (call_machine c) ->
  moves a c lo l v [ins "mov" "q" [reg (if shadow then "rcx" else "rax"); mem (offset shadow i) "rdx"]]
    (put (call_machine c) v shadow i).
Proof.
  intros TLS Space Back Index Base. set (s := call_machine c).
  destruct (inline_word _ _ shadow _ Space Back Index) as (Low & High & Map & _).
  rewrite <- TLS in Low,High,Map.
  assert (Fits : fits_signed S32 (offset shadow i) = true).
  { apply fits_signed_iff. change (-2147483648 <= offset shadow i < 2147483648).
    unfold offset,thread_cc_inline_buffer,thread_cc_inline_aux_buffer. destruct shadow; lia. }
  assert (Addr : effective_address (mkAddress RDX (offset shadow i)) v = tls s + offset shadow i).
  { change (wrap S64 (get_reg S64 RDX v + offset shadow i) = tls s + offset shadow i). rewrite Base,wrap_small; [reflexivity|lia]. }
  eapply decoded_move with (i:=IStore S64 (if shadow then RCX else RAX) (mkAddress RDX (offset shadow i))); [auto| | |].
  - destruct shadow; lazy -[fits_signed offset]; now rewrite Fits.
  - intros p n need Touch. cbn [attempted touches ordinary_footprint] in Touch.
    rewrite Addr in Touch. injection Touch as <- <- <-. do 5 right. split; [reflexivity|].
    exists i. split; [exact Index|]. unfold offset,s. destruct shadow; [right|left]; ring.
  - intro h. cbn [Amd64Step.step]. rewrite Addr. unfold s. now rewrite Map.
Qed.

(** Both stores finish before the caller advances to the next argument.
    A later store can therefore reuse RAX and RCX without changing any
    earlier argument or the stack slots that supply the next one. *)
Lemma store_cell {rt code} (a : addresses rt code) c lo l v i outer :
  tls (call_machine c) = tls (call_machine outer) -> inline_space outer -> backed outer v ->
  0 <= i < 32 -> get_reg S64 RDX v = tls (call_machine c) ->
  let s := call_machine c in
  trace a c lo l (cell_stores i "rdx") v (fun t =>
    (forall r, get_reg S64 r t = get_reg S64 r v) /\ mapped t = mapped v /\
    read_at S64 (bytes t) (tls s + offset false i) = get_reg S64 RAX v /\
    read_at S64 (bytes t) (tls s + offset true i) = get_reg S64 RCX v /\
    forall x, (forall shadow, x < tls s + offset shadow i \/ tls s + offset shadow i + 8 <= x) ->
      bytes t x = bytes v x).
Proof.
  intros TLS Space Back Index Base s. unfold cell_stores,inline_cells. rewrite (proj2 (Z.ltb_lt i 32) (proj2 Index)).
  destruct (write_inline a c lo l v false i outer TLS Space Back Index Base) as (op & suf & args & Eq & Safe & Next).
  injection Eq as <- <- <-. split; [exact Safe|]. intros h pc. exists (put s v false i). split; [apply Next|].
  eapply trace_move; [exact (write_inline a c lo l (put s v false i) true i outer TLS Space Back Index Base)|].
  split; [intros; reflexivity|]. split; [reflexivity|]. unfold put. rewrite !bytes_set_bytes,get_reg_set_bytes.
  split.
  - rewrite read_write_at_apart.
    + rewrite read_write_at_same. apply wrap_small,get_reg_range.
    + left. change (tls s + (128+8*i) + 8 <= tls s + (384+8*i)). lia.
  - split; [rewrite read_write_at_same; apply wrap_small,get_reg_range|].
    intros x Away. unfold write_at. rewrite write_bytes_outside by apply Away. apply write_bytes_outside,Away.
Qed.
