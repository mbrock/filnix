(** The caller checks the byte count before it reads a generic result.
    A one-word result satisfies every scalar or pointer destination.
    The caller reloads its thread pointer because the body may have
    used RSI as a scratch register. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Semantics.
From Backend Require Import SelectTerms Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64ProcedureLoop Amd64AuditDecode Amd64AuditEffect Amd64File Amd64EmitStack Located SelectRep
  SelectFragment SelectMoves SelectReturn SelectCall SelectPanic SelectSpanGuard.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Caller.
Context {rt code} (a : addresses rt code) (c : function_call) (ge : genv) (lo : layout) (l : lconfig).
Let s := call_machine c.

Definition checked v h h' := set_flags h' (binary_flags BCmp S64 (get_reg S64 RDX v) 8)
  (set_reg S64 RSI (tls s) (tested h v)).

Lemma result_size {result : FileCall.exit_contract} rc parent v pc exc retok dst tail :
  rc_framed rc = true -> exit_area rc parent v -> within c parent ->
  frame rc parent v -> tls parent = tls s ->
  Z.land (get_reg S8 RAX v) 1 = 0 -> 8 <= get_reg S64 RDX v < 2^64 -> label_pc code retok = Some dst ->
  fragment result a c ge lo
    (fun t next u => t = Some (Named retok) /\ next = l /\ exists h h', u = checked v h h')
    ([ins "test" "b" [imm 1;reg "al"];ins0 "jnz" [sym exc]] ++ slot_load (rc_cx rc) KThread "rsi" ++
     ins "cmp" "q" [imm 8;reg "rdx"] :: ins0 "jae" [sym retok] :: tail) pc l v.
Proof.
  intros Framed Area [High Limit] [BP [_ [_ [_ Words]]]] TLS Clear Size Label. apply result_test; [exact Clear|]. intro h.
  destruct (exit_link _ _ _ Area Framed) as [_ (d & Slot & Range)].
  unfold slot_load,with_slot. rewrite Slot.
  assert (Thread : contents parent v d = tls s) by (rewrite <- TLS; apply Words; right; right; left; now exists d).
  pose proof (exit_low _ _ _ Area) as Low. pose proof (exit_limit _ _ _ Area) as Floor.
  assert (Addr : effective_address (mkAddress RBP (-d)) (tested h v) = at_slot parent d).
  { change (wrap S64 (get_reg S64 RBP v + -d) = at_slot parent d). pose proof (get_reg_range S64 RBP v).
    rewrite BP,wrap_small; unfold at_slot; lia. }
  assert (Load : moves a c lo l (tested h v) [ins "mov" "q" [Layout.mem (-d) "rbp";reg "rsi"]]
    (set_reg S64 RSI (tls s) (tested h v))).
  { eapply decoded_move with (i:=ILoad S64 (mkAddress RBP (-d)) RSI); [auto| | |].
    - apply decode_stack_load; [|reflexivity]. pose proof (exit_disp _ _ _ Area) as Fit.
      apply fits_signed_iff in Fit. apply fits_signed_iff. lia.
    - intros p n r Touch. cbn [attempted touches ordinary_footprint] in Touch. rewrite Addr in Touch.
      injection Touch as <- <- <-. left. unfold at_slot,stack_slack,s in *. split; [lia|].
      split; [change (stack parent - 8 - d + 8 <= stack (call_machine c) + 8); lia|discriminate].
    - intro tick. cbn [Amd64Step.step]. rewrite Addr.
      pose proof (exit_map _ _ _ Area (at_slot parent d) ltac:(left; unfold at_slot; lia)) as Map.
      change (accessible S64 (at_slot parent d) (tested h v) = true) in Map.
      unfold contents in Thread. change (read_at S64 (bytes (tested h v)) (at_slot parent d) = tls s) in Thread.
      now rewrite Map,Thread. }
  eapply before_report; [exact Load|]. set (t := set_reg S64 RSI (tls s) (tested h v)).
  eapply branch_test with (dst:=dst) (cc:=CondAE) (effect:=binary_flags BCmp S64 (get_reg S64 RDX t) 8);
    [exact Label| |reflexivity|reflexivity|reflexivity|].
  - exists (Basic (Ordinary (IBinary BCmp S64 (SImm 8) RDX))). split; [reflexivity|].
    intros p n r E. rewrite file_attempted_basic in E. discriminate.
  - intro h'. change (get_reg S64 RDX t) with (get_reg S64 RDX v).
    assert (Jump : condition_holds CondAE (flags (checked v h h')) = true).
    { change (negb (get_reg S64 RDX v <? 8) = true). now apply Bool.negb_true_iff,Z.ltb_ge,Size. }
    unfold checked in Jump. fold t in Jump. cbv zeta. rewrite Jump.
    split; [reflexivity|]. split; [reflexivity|]. now exists h,h'.
Qed.
End Caller.
