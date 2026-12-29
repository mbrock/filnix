(** A [[span_test]] computes each endpoint from the original pointer.
    The processor adds a short displacement directly. For a larger
    offset the emitter loads all 64 bits into RSI before adding them. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditEffect Amd64File Located Gimso SelectRep SelectFile SelectFragment SelectMoves
  SelectALU SelectSpill Amd64AllocatedHome.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Ends.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).

Lemma endpoint u off (high : bool) :
  let r := if high then RAX else RDX in
  let other := if high then RDX else RAX in
  let name := if high then "rax" else "rdx" in
  let x := get_reg S64 RAX u in
  trace a c lo l (span_end off name) u (fun v => unchanged u v RAX /\
    get_reg S64 RCX v = get_reg S64 RCX u /\ get_reg S64 other v = get_reg S64 other u /\
    get_reg S64 r v = raw_address x off).
Proof.
  intros r other name x. unfold span_end.
  assert (End : forall v, (v = u \/ v = set_reg S64 RSI (wrap S64 off) u) ->
    let t := set_reg S64 r (raw_address x off) v in unchanged u t RAX /\
    get_reg S64 RCX t = get_reg S64 RCX u /\ get_reg S64 other t = get_reg S64 other u /\
    get_reg S64 r t = raw_address x off).
  { intros v [->| ->] t; unfold t; repeat split; try reflexivity;
      try (rewrite get_set_reg_same by easy; apply wrap_wrap);
      try (unfold other,r; destruct high; reflexivity).
    all: intros q [->|[->|[z ->]]] Ne; unfold r; destruct high; try destruct z; reflexivity. }
  destruct ((_ <=? off) && (off <=? _)) eqn:Short.
  - assert (Fits : fits_signed S32 off = true).
    { apply fits_signed_iff. rewrite andb_true_iff,!Z.leb_le in Short. unfold int32_min,int32_max in Short.
      change (-2147483648 <= off < 2147483648). lia. }
    assert (D : audit_decode (ins "lea" "q" [mem off "rax";reg name]) = Some (Lea (mkAddress RAX off) r)).
    { unfold name,r. destruct high; lazy -[fits_signed]; now rewrite Fits. }
    eapply trace_move; [|apply (End u); auto]. eexists _,_,_. split; [reflexivity|]. split.
    + exists (Basic (Lea (mkAddress RAX off) r)). split; [exact (f_equal (option_map Basic) D)|].
      intros p n need E. rewrite file_attempted_basic in E. discriminate.
    + intros h pc. unfold file_step. cbn [local_call extra_decode helper_form is_ret].
      rewrite (audit_decode_sound rt h _ _ _ D). reflexivity.
  - set (v := set_reg S64 RSI (wrap S64 off) u).
    assert (Wide : wide_immediate_fits (off mod two64) = true).
    { unfold wide_immediate_fits. rewrite andb_true_iff,Z.leb_le,Z.ltb_lt.
      change (-9223372036854775808 <= wrap S64 off < size_modulus S64). pose proof (wrap_range S64 off). lia. }
    assert (Load : moves a c lo l u [ins "movabs" "q" [imm (off mod two64);reg "rsi"]] v).
    { unfold v. rewrite <- (wrap_wrap S64 off). apply (immediate _ _ _ _ _ _ _ _ false); [auto|].
      change (wide_immediate_fits (wrap S64 off) = true) in Wide.
      lazy -[wide_immediate_fits wrap]. now rewrite Wide. }
    eapply trace_app with (prefix:=[ins "movabs" "q" [imm (off mod two64);reg "rsi"]])
      (tail:=[ins "lea" "q" [mem_index 0 "rax" "rsi";reg name]]) (mid:=fun t => t = v);
      [eapply trace_move; [exact Load|reflexivity]|].
    intros t ->. eapply trace_move; [|apply (End v); auto].
    eexists _,_,_. split; [reflexivity|]. split.
    + exists (Basic (IndexedLea (mkAddress RAX 0) RSI r)). split; [destruct high; reflexivity|].
      intros p n need E. rewrite file_attempted_basic in E. discriminate.
    + intros h pc. replace (raw_address x off) with (indexed_target (mkAddress RAX 0) RSI v).
      * destruct high; reflexivity.
      * unfold indexed_target,effective_address,v. cbn [address_base address_displacement].
        rewrite Z.add_0_r, get_set_reg_other by discriminate. rewrite get_set_reg_same by easy.
        now rewrite wrap_add_l,!wrap_add_r.
Qed.
End Ends.
