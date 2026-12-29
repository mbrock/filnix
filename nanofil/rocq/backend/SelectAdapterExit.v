(** The adapter returns one word even when the body returns void.
    It clears both halves of that word for void and clears the
    [[lower]] for an integer. Only a pointer supplies both halves. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitObject Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode
  Amd64AuditEffect Amd64AuditDecodeProof Amd64AllocatedHome Amd64StaticUsesLines Amd64File
  Located Gimso SelectRep SelectFile SelectFragment SelectMoves SelectReturn SelectCall
  SelectPanic SelectThunkExit SelectInline Amd64Xmm SelectMixed.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition source_arg (shadow zero : bool) :=
  if zero then imm 0 else reg (if shadow then "rcx" else "rdx").

Definition result_half (shadow zero : bool) v :=
  if zero then 0 else get_reg S64 (if shadow then RCX else RDX) v.

Definition save_half s v shadow zero := set_bytes
  (write_at S64 (bytes v) (tls s + offset shadow 0) (result_half shadow zero v)) v.

Section Exit.
Context {rt code} (a : addresses rt code) (c : function_call) (ge : genv) (lo : layout) (l : lconfig).
Let s := call_machine c.

(** The adapter writes a single through EDX. This clears the high half
    of RDX even when the body left those bits set in XMM0. *)
Lemma floating_word v k : Layout.float_class k = true ->
  moves a c lo l v (from_xmm k "xmm0" "d")
    (set_reg S64 RDX (wrap (width_of k) (xmm_bits v XMM0)) v).
Proof.
  intro Float. unfold from_xmm,ins0. do 3 eexists. split; [reflexivity|].
  assert (Decode : file_decode code (ins0 (Layout.xmm_move k)
    [reg "xmm0"; reg (reg_name "d" (match k with Single => true | _ => false end))]) =
    Some (Extra (Scalar (FromXmm (width_of k) XMM0 RDX)))) by (destruct k; easy).
  split; [eexists; split; [exact Decode|intros; discriminate]|].
  intros h pc. rewrite (proj1 (scalar_progress a h pc _ _ _ Decode)). cbn [xmm_step].
  destruct k; try discriminate; unfold set_reg; cbn [width_of merge_reg];
    rewrite ?wrap_wrap,?wrap_wider by (cbn; lia); reflexivity.
Qed.

Lemma save_result v shadow zero : inline_space c -> backed c v -> get_reg S64 RBX v = tls s ->
  moves a c lo l v [ins "mov" "q" [source_arg shadow zero; mem (offset shadow 0) "rbx"]]
    (save_half s v shadow zero).
Proof.
  intros Space Back Base.
  destruct (inline_word c v shadow 0 Space Back ltac:(lia)) as (Low & High & Map & _).
  fold s in Low,High,Map. set (p := tls s + offset shadow 0) in *.
  assert (Addr : effective_address (mkAddress RBX (offset shadow 0)) v = p).
  { change (wrap S64 (get_reg S64 RBX v + offset shadow 0) = p). rewrite Base. apply wrap_small. lia. }
  destruct zero.
  - eexists _,_,_. split; [reflexivity|]. split.
    + exists (Basic (Immediate S64 0 (mkAddress RBX (offset shadow 0)))). split; [destruct shadow; reflexivity|].
      intros x n need Touch. rewrite file_attempted_basic in Touch.
      change (Some (effective_address (mkAddress RBX (offset shadow 0)) v,8,Write) = Some (x,n,need)) in Touch.
      rewrite Addr in Touch. injection Touch as <- <- <-. left. do 5 right. split; [reflexivity|].
      exists 0. split; [lia|]. unfold p,s,offset. destruct shadow; [right|left]; ring.
    + intros h pc. set (ln := Ins _ _ _).
      assert (Decode : audit_decode (helper_form ln) = Some (Immediate S64 0 (mkAddress RBX (offset shadow 0))))
        by (destruct shadow; reflexivity).
      unfold file_step. rewrite (audit_decode_sound _ _ _ _ _ Decode). cbn [audit_step].
      rewrite Addr,Map. destruct shadow; reflexivity.
  - eapply decoded_move with (i:=IStore S64 (if shadow then RCX else RDX) (mkAddress RBX (offset shadow 0)));
      [auto|destruct shadow; reflexivity| |].
    + intros x n need Touch. cbn [attempted touches ordinary_footprint] in Touch.
      rewrite Addr in Touch. injection Touch as <- <- <-. do 5 right. split; [reflexivity|].
      exists 0. split; [lia|]. unfold p,s,offset. destruct shadow; [right|left]; ring.
    + intro h. cbn [Amd64Step.step]. now rewrite Addr,Map.
Qed.

Definition clear_half (r : ret_type) (shadow : bool) :=
  match r with RVoid => true | RClass P => false | _ => shadow end.

Lemma exit_lines r res done : In r [RVoid; RClass W; RClass L; RClass P] ->
  Abi.adapter_return r = Some res ->
  tl (generic_entry_call res 0 done) =
    [ins "test" "b" [imm 1;reg "al"]; ins0 "jnz" [sym done];
     ins "mov" "q" [source_arg false (clear_half r false); mem (offset false 0) "rbx"];
     ins "mov" "q" [source_arg true (clear_half r true); mem (offset true 0) "rbx"];
     ins "mov" "l" [imm 8;reg "edx"];label done].
Proof. intros [<-|[<-|[<-|[<-|[]]]]] H; injection H as <-; reflexivity. Qed.

Definition result_buffer r v := save_half s (save_half s v false (clear_half r false)) true (clear_half r true).

Lemma buffer_stack r v p : inline_space c -> backed c v ->
  limit s - stack_slack <= p <= stack s ->
  read_at S64 (bytes (result_buffer r v)) p = read_at S64 (bytes v) p.
Proof.
  intros Space Back Range.
  assert (Away : forall shadow, p+8 <= tls s + offset shadow 0 \/ tls s + offset shadow 0 + 8 <= p).
  { intro shadow. destruct (inline_word c v shadow 0 Space Back ltac:(lia)) as (_ & _ & _ & Apart).
    fold s in Apart. specialize (Apart (Z.max p (tls s + offset shadow 0))). lia. }
  unfold result_buffer,save_half. rewrite !bytes_set_bytes. now rewrite !read_write_at_apart by apply Away.
Qed.

Definition restored r v bx h :=
  let u := set_reg S64 RDX 8 (result_buffer r (tested h v)) in
  set_reg S64 RSP (stack v + 16) (pop RBX (stack v) bx u).

(** The body has already popped its own return address. The adapter
    now finds the caller's RBX at the stack pointer and the caller's
    return address eight bytes above it. *)
Theorem exit_adapter {result : FileCall.exit_contract} r res done pc v bx last :
  In r [RVoid; RClass W; RClass L; RClass P] -> Abi.adapter_return r = Some res ->
  inline_space c -> backed c v -> get_reg S64 RBX v = tls s -> get_reg S64 RAX v = 0 ->
  limit s - stack_slack <= stack v -> stack v + 8 <= stack s ->
  accessible S64 (stack v) v = true -> accessible S64 (stack v + 8) v = true ->
  read_at S64 (bytes v) (stack v) = bx -> (last < List.length code)%nat ->
  read_at S64 (bytes v) (stack v + 8) = address_of a last ->
  fragment result a c ge lo
    (fun dst next t => dst = Some (Resume last) /\ next = l /\ exists h, t = restored r v bx h)
    (tl (generic_entry_call res 0 done) ++ [ins "pop" "q" [reg "rbx"]; ins0 "ret" []]) pc l v.
Proof.
  intros Kind Res Space Back Base Clear Low High Map Map' BX Bound Addr.
  rewrite (exit_lines r res done Kind Res). apply result_test; [now apply clear_bit|]. intro h.
  set (t := tested h v). set (u := set_reg S64 RDX 8 (result_buffer r t)).
  set (z := pop RBX (stack v) bx u).
  assert (SP : stack z = stack v + 8).
  { unfold z,pop,stack. rewrite get_set_reg_other,get_set_reg_same by easy.
    apply wrap_small. pose proof (get_reg_range S64 RSP s). pose proof (get_reg_range S64 RSP v).
    unfold stack in High. lia. }
  eapply before_report; [apply save_result; [exact Space|exact Back|exact Base]|].
  eapply before_report; [apply save_result; [exact Space|exact Back|exact Base]|].
  eapply before_report with (v:=u); [apply small_constant; [unfold two32; lia|reflexivity]|].
  eapply before_report with (v:=z).
  { unfold z. eapply pop_word; [reflexivity|eauto|reflexivity|fold s; lia|exact Map|].
    change (read_at S64 (bytes (result_buffer r t)) (stack v) = bx).
    rewrite buffer_stack by (try assumption; try exact Back; lia). exact BX. }
  eapply return_inside with (entry:=z) (next:=l); [exact Bound| | |reflexivity|fold s; lia|apply rt_refl|].
  - unfold caller_pc. rewrite SP.
    change (read_at S64 (bytes (result_buffer r t)) (stack v + 8) = address_of a last).
    rewrite buffer_stack by (try assumption; try exact Back; lia). exact Addr.
  - rewrite SP. exact Map'.
  - split; [reflexivity|]. split; [reflexivity|]. exists h. rewrite SP.
    replace (stack v + 8 + 8) with (stack v + 16) by lia. reflexivity.
Qed.

Lemma restored_word r v bx h shadow :
  read_at S64 (bytes (restored r v bx h)) (tls s + offset shadow 0) =
    result_half shadow (clear_half r shadow) v.
Proof.
  unfold restored,pop. cbn [bytes set_reg].
  unfold result_buffer,save_half. rewrite !bytes_set_bytes. destruct shadow.
  - rewrite read_write_at_same. unfold result_half. destruct (clear_half r true);
      [reflexivity|apply wrap_small,get_reg_range].
  - rewrite read_write_at_apart by (left; change (tls s + 128 + 8 <= tls s + 384); lia).
    rewrite read_write_at_same. unfold result_half. destruct (clear_half r false);
      [reflexivity|apply wrap_small,get_reg_range].
Qed.
End Exit.
