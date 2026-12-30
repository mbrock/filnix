(** The processor uses the difference between the field address and
    the [[lower]] as an index into the [[aux]] array. The indexed move
    replaces that index with the lower word stored in the array. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditEffect Amd64File Amd64NativeHeap Amd64Checks
  Amd64Guarded Amd64ProcedureFlow Amd64AuditGuardArrival Amd64ShadowRead Located SelectRep SelectFile
  SelectFootprint SelectRetained SelectScalar SelectTerms SelectMoves Gimso.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Shadow.
Context {OutsideStep : OpenIR.effect}.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).

Lemma indexed_move u aux delta :
  let slot := aux + delta in
  get_reg S64 RDX u = aux -> get_reg S64 RSI u = wrap S64 delta ->
  0 <= slot < size_modulus S64 -> accessible S64 slot u = true ->
  FileCall.owned c (lc_mem l) u slot 8 Read ->
  moves a c lo l u [ins "mov" "q" [mem_index 0 "rdx" "rsi";reg "rsi"]]
    (set_reg S64 RSI (read_at S64 (bytes u) slot) u).
Proof.
  intros slot D I Range Access Own.
  assert (At : indexed_target (mkAddress RDX 0) RSI u = slot).
  { unfold indexed_target,effective_address. cbn [address_base address_displacement].
    now rewrite Z.add_0_r, D,I,wrap_add_l,wrap_add_r,wrap_small by assumption. }
  eexists _,_,_. split; [reflexivity|]. split.
  - exists (Basic (IndexedLoad (mkAddress RDX 0) RSI RSI)). split; [reflexivity|].
    intros p n r Touch. rewrite file_attempted_basic in Touch. cbn [attempted touches] in Touch.
    rewrite At in Touch. injection Touch as <- <- <-. now left.
  - intros h pc. unfold file_step. cbn [local_call extra_decode helper_form is_ret].
    assert (Decode : audit_decode (Ins "mov" (Some "q") [mem_index 0 "rdx" "rsi";reg "rsi"]) =
      Some (IndexedLoad (mkAddress RDX 0) RSI RSI)) by reflexivity.
    rewrite (audit_decode_sound rt h _ _ u Decode).
    cbn [audit_step]. now rewrite At,Access.
Qed.

(** The processor first copies the address so that subtracting the
    start of the object will not destroy the address it needs later.
    The subtraction changes the flags, but the next test replaces them. *)
Lemma offset_segment_by {result : FileCall.exit_contract} (mode : routing a) ge cut rep pc s x base aux :
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c in
  let slot := aux + (x-base) in
  get_reg S64 RAX s = x -> get_reg S64 RCX s = base -> get_reg S64 RDX s = aux ->
  0 <= slot < size_modulus S64 -> accessible S64 slot s = true ->
  (forall u, bytes u = bytes s -> mapped u = mapped s -> FileCall.owned c (lc_mem l) u slot 8 Read) ->
  placed_at code pc [ins "mov" "q" [reg "rax";reg "rsi"];
    ins "sub" "q" [reg "rcx";reg "rsi"]; ins "mov" "q" [mem_index 0 "rdx" "rsi";reg "rsi"]] ->
  cut (S pc) = false -> cut (S (S pc)) = false ->
  (forall t, shadow_keeps s t -> get_reg S64 RSI t = read_at S64 (bytes s) slot ->
    run (cut (S (S (S pc)))) l (S (S (S pc))) t) -> run false l pc s.
Proof.
  intros run slot A C D Range Map Own Here One Two Done.
  destruct (placed_tail _ _ _ _ Here) as [First Rest].
  destruct (placed_tail _ _ _ _ Rest) as [Second Tail].
  destruct (placed_tail _ _ _ _ Tail) as [Third _].
  set (u := set_reg S64 RSI (get_reg S64 RAX s) s).
  eapply routed_line; [exact First|apply ordinary_here; discriminate| |].
  - exists (Basic (Ordinary (IMov S64 (SReg RAX) RSI))). split; [reflexivity|].
    intros p n r Touch. rewrite file_attempted_basic in Touch. discriminate.
  - intro h. change (exists next, lreachable ge lo l next /\ run (cut (S pc)) next (S pc) u).
    exists l. split; [apply rt_refl|]. rewrite One. eapply routed_line; [exact Second|apply ordinary_here; discriminate| |].
    + exists (Basic (Ordinary (IBinary BSub S64 (SReg RCX) RSI))). split; [reflexivity|].
      intros p n r Touch. rewrite file_attempted_basic in Touch. discriminate.
    + intro h'. set (i := get_reg S64 RSI u). set (j := get_reg S64 RCX u).
      set (v := set_flags h' (binary_flags BSub S64 i j) (set_reg S64 RSI (wrap S64 (i-j)) u)).
      change (exists next, lreachable ge lo l next /\ run (cut (S (S pc))) next (S (S pc)) v).
      exists l. split; [apply rt_refl|]. rewrite Two.
      assert (I : i = x) by (unfold i,u; rewrite get_set_reg_same by reflexivity; now rewrite wrap_small by apply get_reg_range).
      assert (J : j = base) by exact C.
      assert (Delta : get_reg S64 RSI v = wrap S64 (x-base)).
      { unfold v. rewrite get_reg_set_flags,get_set_reg_same by reflexivity. now rewrite wrap_wrap,I,J. }
      destruct (indexed_move v aux (x-base) D Delta Range Map (Own v eq_refl eq_refl))
        as (op & suf & args & Line & Permit & Step). injection Line as <- <- <-.
      eapply routed_line; [exact Third|apply ordinary_here; discriminate|exact Permit|]. intro h''. rewrite Step. exists l. split; [apply rt_refl|].
      apply Done.
      * split; [reflexivity|]. split; [reflexivity|]. intros g _ N.
        unfold v,u. now rewrite regs_set_reg_other,regs_set_flags,!regs_set_reg_other by assumption.
      * rewrite get_set_reg_same by reflexivity. apply wrap_small,read_at_range.
Qed.
End Shadow.
