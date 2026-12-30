(** A fixed function ignores extra arguments in the buffer. If the
    packet is too short, the adapter reports the missing arguments
    before reading any cells. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Machine Amd64Memory Amd64Flow Amd64Procedure
  Amd64ProcedureLoop Amd64File Amd64AuditWorld Located Gimso SelectTerms SelectRep SelectRuntime
  SelectFile SelectFragment SelectGenericEntry SelectGenericShort SelectPacket.
From Backend Require Import BufferBody.
From Backend Require SelectGenericWords.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Lemma extra f ys xs tail : variadic_func f = false ->
  packet_frame f (ys,xs ++ tail) = packet_frame f (ys,xs).
Proof. intro Fixed. unfold packet_frame. now rewrite Fixed. Qed.

Lemma loads ps args xs more words : (List.length ps <= List.length args)%nat ->
  (List.length ps <= List.length xs)%nat ->
  SelectGenericWords.convert ps (args ++ more) (xs ++ words) = SelectGenericWords.convert ps args xs.
Proof.
  intros A X. unfold SelectGenericWords.convert. rewrite !firstn_app, (proj2 (Nat.sub_0_le _ _) A), (proj2 (Nat.sub_0_le _ _) X).
  now rewrite !firstn_O, !app_nil_r.
Qed.

(** The size test runs before the first argument load. On a short
    packet it jumps to the reporter, so no proof about the missing
    cells or the private body is needed. *)
Theorem short {rt code} (a : addresses rt code) (result : FileCall.exit_contract) w md c ge lo l pc fail dst tail :
  let s := call_machine c in let f := call_function c in let need := 8 * Z.of_nat (List.length (fn_params f)) in
  body w md c -> variadic_func f = false -> need < 2147483648 ->
  16 <= stack s -> limit s - stack_slack <= stack s - 16 ->
  get_reg S64 RDX s = 8 * Z.of_nat (List.length (call_arguments c)) ->
  (List.length (call_arguments c) < List.length (fn_params f))%nat ->
  label_pc code fail = Some dst -> label_pc code "filc_cc_args_check_failure" = None ->
  lfinal ge lo l (Semantics.Trap ArgumentSize) ->
  fragment result a c ge lo (fun jump next v => jump = Some (Named fail) /\ next = l /\
    fragment result a c ge lo (fun _ _ _ => False) (tl (EmitObject.short_args fail need)) dst l v)
    (start fail need ++ tail) pc l s.
Proof.
  intros s f need Body Fixed Bound Low Floor Size Few Fail External Final.
  assert (Small : 0 <= need < 2147483648) by (unfold need in *; lia).
  refine (size_test a c ge lo l s pc fail dst need tail _ Small ltac:(fold s; lia) ltac:(fold s; lia) _ Fail _).
  - apply all_mapped_spec. intros i I. change (0 <= i < 8) in I. apply (pages _ _ _ Body). fold s. lia.
  - intro h. assert (Test : get_reg S64 RDX s < need) by (unfold need; lia).
    rewrite (proj2 (Z.ltb_lt _ _) Test). split; [reflexivity|]. split; [reflexivity|].
    assert (SP : stack (compared s need h) = stack s - 8).
    { change (wrap S64 (wrap S64 (stack s - 8)) = stack s - 8). rewrite wrap_wrap.
      apply wrap_small. pose proof (get_reg_range S64 RSP s). unfold stack in *. lia. }
    apply report_short; [exact Small|fold s; lia|fold s; lia|exact External|exact Final].
Qed.
