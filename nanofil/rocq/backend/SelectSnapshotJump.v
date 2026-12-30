(** The adapter needs the address of the function body. It reads
    that address from a slot the linker filled in, then pushes its
    return address and calls the body. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import SelectRouting Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Asm
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64AuditDecode Amd64File
  Located Gimso SelectRep SelectTerms SelectFile SelectRoutes SelectFastCall SelectSnapshotPredict.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition jump name := [ins "mov" "q" [reg "rbx";reg "rdi"]; ins "lea" "q" [rip name;reg "rsi"];indirect_line].

Lemma enter {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt code}
    (a : addresses rt code) (mode : routing a) ge lo cut rep c l pc v name body target :
  let s := call_machine c in let run := run_by mode FileCall.owned result ge lo cut rep c in
  let resume := (pc+3)%nat in
  linked_word rt name 0 = Some body -> body_read rt code body 8 Read ->
  accessible S64 body v = true -> read_at S64 (bytes v) body = address_of a target ->
  (forall u, line_at a (SelectRuntime.word_at u (get_reg S64 RSI u)) = Some target -> stays mode SelectFastCall.indirect_line u) ->
  (target < List.length code)%nat -> (resume < List.length code)%nat ->
  8 <= stack v <= stack s -> limit s - stack_slack <= stack v - 8 ->
  accessible S64 (stack v-8) v = true -> placed_at code pc (jump name) ->
  cut (S pc) = false -> cut (S (S pc)) = false ->
  run (cut target) l target (push_address (prepared v body) (address_of a resume)) -> run false l pc v.
Proof.
  intros s run resume Link Own Map Word LocalTarget Bound Next Range Low Push Here First Second Done.
  unfold linked_word in Link. destruct (symbol_address _ _) as [p|] eqn:Addr; [|discriminate].
  destruct (_ && _)%bool eqn:Fit; [|discriminate]. rewrite Z.add_0_r in Link. injection Link as ->.
  rewrite !Bool.andb_true_iff,!Z.leb_le in Fit.
  unfold jump in Here. apply placed_cons in Here as [Move Here]. apply placed_cons in Here as [Lea Here].
  apply placed_cons in Here as [Call _].
  eapply routed_line; [exact Move|apply ordinary_here; discriminate|eexists; split; [reflexivity|intros; discriminate]|].
  intro h. exists l. split; [apply rt_refl|]. set (u := set_reg S64 RDI (get_reg S64 RBX v) v).
  change (run (cut (S pc)) l (S pc) u). rewrite First.
  eapply routed_line; [exact Lea|apply ordinary_here; discriminate|eexists; split; [reflexivity|intros; discriminate]|]. intro h1.
  assert (Step : forall z j, file_step a h1 j (ins "lea" "q" [rip name;reg "rsi"]) z = Some (Go (S j),set_reg S64 RSI body z))
    by (intros; lazy -[symbol_address set_reg]; now rewrite Addr).
  rewrite Step. exists l. split; [apply rt_refl|]. rewrite Second. set (t := prepared v body) in *.
  change (run false l (S (S pc)) t).
  assert (D : file_decode code indirect_line = Some (Extra (Indirect (mkAddress RSI 0)))) by reflexivity.
  assert (At : effective_address (mkAddress RSI 0) t = body).
  { change (wrap S64 (get_reg S64 RSI (set_reg S64 RSI body u)+0) = body).
    rewrite get_set_reg_same,Z.add_0_r,wrap_wrap by reflexivity. apply wrap_small. lia. }
  assert (SP : wrap S64 (stack v-8) = stack v-8) by
    (apply wrap_small; pose proof (get_reg_range S64 RSP v); unfold stack in *; lia).
  unfold resume in *. replace (pc+3)%nat with (S (S (S pc))) in * by lia.
  eapply routed_line; [exact Call| | |].
  - apply LocalTarget. unfold t,prepared. rewrite get_set_reg_same by reflexivity.
    rewrite (wrap_small S64 body) by lia. change (line_at a (read_at S64 (bytes v) body) = Some target).
    apply resolve. now split.
  - eexists. split; [exact D|]. intros p z r [Load|[_ Write]].
    + injection Load as <- <- <-. rewrite At. right. left. left. now right.
    + change (Some (wrap S64 (stack v-8),8,Syntax.Write) = Some (p,z,r)) in Write.
      rewrite SP in Write. injection Write as <- <- <-. left. left. fold s. intuition lia.
  - intro h2. rewrite (extra_decoded a h2 _ _ _ t D). cbn [extra_step].
    assert (Target : line_at a (read_at S64 (bytes v) body) = Some target) by (apply resolve; now split).
    rewrite At. change (accessible S64 body t) with (accessible S64 body v). change (bytes t) with (bytes v).
    rewrite Map,Target. unfold enter_local. change (get_reg S64 RSP t) with (stack v).
    apply Nat.ltb_lt in Next. rewrite Next,SP. change (accessible S64 (stack v-8) t) with (accessible S64 (stack v-8) v).
    rewrite Push. exists l. split; [apply rt_refl|]. unfold push_address in Done. change (stack t) with (stack v) in Done. now rewrite SP in Done.
Qed.
