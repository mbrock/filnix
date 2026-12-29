(** When a caller passes arguments on the stack, it must reclaim that
    space after the callee returns. It adds the number of bytes it
    reserved to the stack pointer. This changes the flags but leaves
    both result registers alone. *)

From Stdlib Require Import List String ZArith Bool Relations Lia.
From Nanofil Require Import Syntax Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode
  Amd64AuditDecodeProof Amd64File Located Gimso SelectRep SelectFile SelectFragment
  SelectReservation SelectHomes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition packet_bytes c := stack_bytes (stack_words (call_function c)).

Definition released pop h v := if pop >? 0 then
  set_flags h (binary_flags BAdd S64 (stack v) (wrap S64 pop))
    (set_reg S64 RSP (binary_value BAdd S64 (stack v) (wrap S64 pop)) v)
  else v.

Lemma released_stack pop h v : 0 <= pop -> stack (released pop h v) = wrap S64 (stack v + pop).
Proof.
  intro Pos. unfold released. destruct (pop >? 0) eqn:E.
  - unfold stack. rewrite get_reg_set_flags,get_set_reg_same by lia.
    cbn [binary_value]. now rewrite wrap_wrap,wrap_add_r.
  - rewrite Z.gtb_ltb,Z.ltb_ge in E. replace pop with 0 by lia.
    rewrite Z.add_0_r. symmetry. apply wrap_small,get_reg_range.
Qed.

Lemma released_reg pop h v z r : r <> RSP -> get_reg z r (released pop h v) = get_reg z r v.
Proof.
  intro Other. unfold released. destruct (pop >? 0); [|reflexivity].
  rewrite get_reg_set_flags. now apply get_set_reg_other.
Qed.

Lemma released_bytes pop h v : bytes (released pop h v) = bytes v.
Proof. unfold released. destruct (pop >? 0); reflexivity. Qed.

Lemma released_map pop h v : mapped (released pop h v) = mapped v.
Proof. unfold released. destruct (pop >? 0); reflexivity. Qed.

(** The caller measures its frame from the stack pointer before it
    reserved the packet. Both the return and the addition wrap at
    machine width, but the restored frame address fits in a word. *)
Lemma released_floor pop h v s floor : 0 <= pop -> stack v = wrap S64 (stack s + 8) ->
  stack s + 8 + pop = floor -> 0 <= floor < size_modulus S64 -> stack (released pop h v) = floor.
Proof. intros Pos SP Eq Range. now rewrite released_stack,SP,wrap_add_l,Eq,wrap_small by lia. Qed.

Lemma release_step {functions : FileCall.table} {rt code} (a : addresses rt code) c ge lo post pc l v pop tail :
  0 <= pop <= stack_slack - 16 ->
  (forall h, fragment (FileCall.result functions) a c ge lo post tail
    (pc + List.length (release pop))%nat l (released pop h v)) ->
  fragment (FileCall.result functions) a c ge lo post (release pop ++ tail) pc l v.
Proof.
  intros Room Next. unfold release,released in *. destruct (pop >? 0) eqn:E.
  2: { rewrite Nat.add_0_r in Next. exact (Next (fun _ => false)). }
  assert (Fits : fits_signed S32 pop = true).
  { apply fits_signed_iff. change (-2147483648 <= pop < 2147483648). unfold stack_slack in Room. lia. }
  assert (Decode : audit_decode (ins "add" "q" [imm pop;reg "rsp"]) =
    Some (Ordinary (IBinary BAdd S64 (SImm pop) RSP))).
  { lazy -[fits_signed]. now rewrite Fits. }
  split.
  - exists (Basic (Ordinary (IBinary BAdd S64 (SImm pop) RSP))). split.
    + change (file_decode code (ins "add" "q" [imm pop;reg "rsp"])) with
        (option_map Basic (audit_decode (ins "add" "q" [imm pop;reg "rsp"]))). now rewrite Decode.
    + intros p n r T. rewrite file_attempted_basic in T. discriminate.
  - intro h. unfold file_step. cbn [app ins local_call extra_decode helper_form is_ret].
    rewrite (audit_decode_sound rt h _ _ v Decode).
    cbn [imm reg audit_step Amd64Step.step binary_writes advance_file next_pc resume_pc option_map].
    exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
    specialize (Next h). cbn [List.length] in Next. now rewrite Nat.add_1_r in Next.
Qed.
