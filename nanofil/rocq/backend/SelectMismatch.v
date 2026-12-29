(** A call whose signature differs from the function object's signature
    jumps over the fast call. The caller still has its saved arguments
    when it starts filling the thread's inline buffer. *)

From Stdlib Require Import List String ZArith Bool Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64File Amd64Checks
  Located Gimso SelectRep SelectFile SelectFragment SelectALU SelectSpill SelectSpanGuard SelectFastGuard.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma mismatch {rt code} (a : addresses rt code) c ge lo l (functions : FileCall.table)
  u n b sig tag generic dst pc tail :
  symbol_address rt (function_object_symbol (name_text n)) = Some (b-16) ->
  16 <= b < 2^48 -> get_reg S64 RCX u = b -> accessible S64 (b+16) u = true ->
  read_at S64 (bytes u) (b+16) = tag -> 0 <= sig < size_modulus S64 -> tag <> sig ->
  label_pc code generic = Some dst ->
  fragment (FileCall.result functions) a c ge lo
    (fun t next v => t = Some (Named generic) /\ next = l /\ unchanged u v RAX)
    (compare_lines sig generic ++ tail) pc l u.
Proof.
  intros Link Range C Map Word Fits Diff Target. unfold compare_lines. rewrite <- app_assoc.
  eapply prefix_trace; [exact (signature_flags a c lo l _ _ _ _ _ Link Range C Map Word Fits)|].
  intros v [Flag Same]. apply Z.eqb_neq in Diff. rewrite Diff in Flag. split.
  - exists (Basic (Jump (Some CondNE) generic)). split; [reflexivity|].
    intros p z r Touch. rewrite file_attempted_basic in Touch. discriminate.
  - intro h. set (j := (pc + List.length (signature_test sig))%nat).
    assert (Step : file_step a h j (ins0 "jne" [sym generic]) v = Some (Go dst,v)).
    { change (option_map (fun k => (Go k,v)) (resume_pc code (S j)
        (if negb (flags v ZF) then Some generic else None)) = Some (Go dst,v)).
      rewrite Flag. cbn [negb resume_pc]. now rewrite Target. }
    rewrite Step. exists l. split; [apply rt_refl|]. right. exists (Named generic). split; [exact Target|auto].
Qed.
