(** The processor loads the payload after the helper advances the
    cursor. The [[capability]] came from the old list. The bytes come
    from the new memory, which can differ when the two overlap. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditEffect Amd64File Amd64AllocatedHome
  Located SelectRep SelectFile SelectTerms SelectMoves SelectALU SelectSpill.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition fetch (half : bool) := ins "mov" (if half then "l" else "q")
  [mem 0 "rax"; reg (if half then "eax" else "rax")].

Lemma payload_move {rt code} (a : addresses rt code) c lo l s u addr half :
  let fr := lc_frame l in let e := view (lo_place lo (lf_fn fr)) (lf_store fr) in
  let z := width half in let x := read_at z (bytes s) addr in
  cursor_read (lf_at fr) e (lc_mem l) addr (operand_size z) Read ->
  accessible z addr s = true -> unchanged s u RCX -> get_reg S64 RAX u = addr ->
  exists t, moves a c lo l u [fetch half] t /\ unchanged s t RAX /\
    get_reg S64 RAX t = x /\ get_reg S64 RCX t = get_reg S64 RCX u.
Proof.
  intros fr e z x Allowed Access (B & M & Regs) Addr.
  assert (At : effective_address (mkAddress RAX 0) u = addr).
  { unfold effective_address. cbn [address_base address_displacement]. now rewrite Z.add_0_r,wrap_small by apply get_reg_range. }
  set (t := set_reg z RAX x u). exists t. split.
  - unfold fetch. do 3 eexists. split; [reflexivity|]. split.
    + exists (Basic (Ordinary (ILoad z (mkAddress RAX 0) RAX))). split; [destruct half; reflexivity|].
      intros p n r Touch. rewrite file_attempted_basic in Touch. injection Touch as <- <- <-. rewrite At.
      right. right. split; [reflexivity|]. split; [reflexivity|]. right. right. now left.
    + intros h pc. unfold file_step. cbn [local_call extra_decode helper_form is_ret].
      assert (Decode : audit_decode (fetch half) = Some (Ordinary (ILoad z (mkAddress RAX 0) RAX))) by (destruct half; reflexivity).
      unfold fetch,ins in Decode. rewrite (audit_decode_sound rt h _ _ u Decode). cbn [audit_step Amd64Step.step].
      unfold accessible in *. now rewrite At,M,Access,B.
  - split.
    + split; [exact B|]. split; [exact M|]. intros r Obs Ne. unfold t. rewrite get_set_reg_other by assumption.
      apply Regs; [exact Obs|]. destruct Obs as [->|[->|[g ->]]]; try destruct g; discriminate.
    + split; [|apply get_set_reg_other; discriminate].
      assert (Small : wrap z x = x) by (apply wrap_small,read_at_range).
      change (wrap S64 (merge_reg z (regs u RAX) x) = x).
      replace (merge_reg z (regs u RAX) x) with (wrap z x) by (destruct half; reflexivity).
      rewrite Small. apply wrap_small. destruct (read_at_range z (bytes s) addr) as [Lo Hi].
      split; [exact Lo|]. eapply Z.lt_le_trans; [exact Hi|]. unfold z. destruct half; vm_compute; easy.
Qed.
