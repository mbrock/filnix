(** A ten-byte operand may cross the end of an object even
    when a quadword at the same address would fit. We use
    the full width to prove permission at the actual attempt.

    We account for the temporary stores below the stack
    pointer as well as the payload. Every other object's
    header and contents survive the whole sequence. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Validate.
From Backend Require Import Text Asm Plan Abi Layout EmitOps EmitInst Regs Amd64Word
  Amd64Memory Amd64Machine Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Procedure
  Amd64Reload Amd64ProcedureFlow Amd64LoopGuard Amd64LoopAttempt Amd64X87
  Amd64NativeReuseSetup Amd64LocalAccessKinds Amd64StaticUsesMappedX87 Amd64X87Setup
  Amd64NativePolicy Amd64NativeOperand Amd64NativeHeader Amd64NativeCompilation
  Amd64NativeReuse Amd64NativeReusePolicy Amd64StaticUsesHistory Amd64X87Operand
  Amd64Access Amd64Guarded Amd64NativeObject Amd64NativeHeap.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Separating the scratch space

    A constant uses ten bytes in the red zone. We ask that
    the caller place this space outside the objects described
    by the region table. *)

Definition separate_scratch m u :=
  let sp := get_reg S64 RSP u in
  16 <= sp /\ forall b obj, object_region b (m_regions m) = Some obj ->
    sp - 6 <= addr b - 16 \/ Z.max (addr b) (r_end obj) <= sp - 16.

Lemma scratch_preserves m em ac u v :
  separate_scratch m u -> extended_ready em ac u v ->
  same_headers m u v /\
  forall b obj, object_region b (m_regions m) = Some obj ->
    forall a, addr b - 16 <= a < r_end obj -> bytes v a = bytes u a.
Proof.
  intros [Enough Apart] Ready.
  pose proof (extended_scratch _ _ _ _ Ready Enough) as Scratch.
  split.
  - split; [exact (extended_mapping _ _ _ _ Ready)|].
    intros b reg Region a Span. specialize (Apart _ _ Region). apply Scratch. lia.
  - intros b reg Region a Span. specialize (Apart _ _ Region). apply Scratch. lia.
Qed.

Definition extended_result em ac u t p :=
  match ac with
  | AStore Wx _ src _ =>
      exists w, pushed_word (reuse_context em) src u = Some w /\
        read_bytes 10 (bytes t) p = w mod 2 ^ 80 /\ x87 t = x87 u
  | _ => bytes t = bytes u /\ x87 t = read_bytes 10 (bytes u) p :: x87 u
  end.

Lemma extended_result_bits em ac x u v t need p :
  extended_payload ac x need ->
  extended_ready em ac u v -> 16 <= get_reg S64 RSP u ->
  extended_effect v t need p ->
  extended_result em ac u t p.
Proof.
  intros Extended Ready Enough (_ & _ & _ & Change).
  pose proof (extended_bits _ _ _ _ Ready Enough) as Source.
  destruct Extended.
  - cbn [extended_value] in Source. subst v. exact Change.
  - destruct Source as (_ & w & Load & Stack).
    destruct Change as (word & Taken & _ & Write).
    rewrite Stack in Taken. injection Taken as -> Tail. exists word. split; [exact Load|]. now split.
Qed.

(** ## Authorization of the actual operand

    The earlier guard describes a complete pair of words.
    At a reused access the second word can live elsewhere
    because the instruction only needs the address. *)

Definition extended_permission rt h m ro base c em ac u v need :=
  let p := get_reg S64 RAX v in
  let l := local_extended_line need in
  access_res m p c 10 need 8 = Some ok /\ outside_headers m p 10 /\
  same_headers m u v /\ represents_headers m ro v /\
  (x87_mapped p v = false -> procedure_step rt h l v = None) /\
  forall act t, procedure_step rt h l v = Some (act,t) ->
    x87_mapped p v = true /\ act = Continue None /\
    extended_result em ac u t p /\
    same_headers m u t /\ represents_headers m ro t /\
    forall other obj, object_region other (m_regions m) = Some obj ->
      base <> addr other -> forall a, addr other - 16 <= a < r_end obj ->
        bytes t a = bytes u a.

Theorem extended_preserves_objects rt h m ro base c w em ac x u v need :
  separate_objects m -> represents_headers m ro u ->
  native_root m ro base c -> get_reg S64 RCX w = base ->
  separate_scratch m u -> extended_payload ac x need ->
  extended_attempt rt h w em ac u v None need ->
  extended_permission rt h m ro base c em ac u v need.
Proof.
  intros Apart Headers Root Base Red Extended (B & M & Ready & P & Policy & Transfer & _).
  pose proof (headers_at_operand _ _ _ _ _ _ Headers Root (eq_sym B) (eq_sym M) Base) as Input.
  pose proof (proj1 (native_permission _ _ _ _ 10 need 8 ltac:(reflexivity) Base Input) Policy) as Pass.
  destruct (native_live _ _ _ _ 10 need 8 ltac:(reflexivity) Base Input Policy)
    as (i & reg & flag & <- & _ & Found & _ & _ & Lower & Upper).
  rewrite <- P in Pass, Lower, Upper.
  pose proof (payload_misses_headers _ _ _ _ _ Apart Found Lower Upper) as Clear.
  destruct (scratch_preserves _ _ _ _ _ Red Ready) as [Keep Bytes].
  destruct Transfer as (_ & Fault & Step).
  split; [exact Pass|]. split; [exact Clear|]. split; [exact Keep|].
  split; [exact (headers_unchanged _ _ _ _ Headers Keep)|]. split; [exact Fault|].
  intros act t Run. destruct (Step _ _ Run) as (Mapped & Next & Change & Frame).
  split; [exact Mapped|]. split; [exact Next|].
  split; [exact (extended_result_bits _ _ _ _ _ _ _ _ Extended Ready (proj1 Red) Change)|].
  pose proof (write_misses_headers _ _ _ _ _ Clear (proj1 Change) Frame) as Same.
  pose proof (same_headers_trans _ _ _ _ Keep Same) as Both.
  split; [exact Both|]. split; [exact (headers_unchanged _ _ _ _ Headers Both)|].
  intros other obj Region Different a Span.
  rewrite <- (Bytes _ _ Region a Span). apply Frame.
  specialize (Apart _ _ _ _ Found Region ltac:(congruence)). lia.
Qed.
