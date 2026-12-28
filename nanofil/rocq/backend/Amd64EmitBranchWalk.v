(** The checker verifies the destinations of both
    branches. To determine which one execution takes,
    we also need the value compared by the machine.
    Here we follow the flags set by a comparison and
    the jump that consumes them. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Labels Amd64Procedure Amd64ProcedureFlow
  Amd64ProcedureLoop Amd64LoopAttempt Amd64LoopTrace Amd64Observation
  Amd64AuditDecode Amd64AuditDecodeProof Amd64ReadbackTrace.
From Backend Require Import Layout EmitInst Amd64Checks Amd64Guarded Amd64LoopGuard
  Amd64AuditDecodedRange Amd64AuditGuardArrival Amd64LocationEntry.
From Backend Require Import Amd64AuditWorld Amd64AuditState Amd64AuditFacts
  Amd64AuditClaims Amd64AuditRegisters Amd64AuditEffect Amd64AuditAccess
  Amd64AuditPermit Amd64AuditCheck Amd64AuditControl Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditArea Amd64ReadbackCheck Amd64ByteDenial Amd64EmitWalk
  Amd64EmitWalkABI Amd64Poll Amd64EmitPrepared Amd64EmitPrivate Amd64EmitAttempts Amd64EmitResume.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma walk_single rt hs code tick pc v op dst t ip :
  decoded_at code pc [op] ->
  audit_step rt (hs tick pc) op v = Some (Continue dst,t) ->
  next_pc code pc dst = Some ip ->
  walk rt hs code tick pc v (payload_events op v) (S tick) ip t.
Proof.
  intros Decode Step To. destruct (Decode 0%nat op eq_refl) as (l & At & Read).
  rewrite Nat.add_0_r in At. exact (walk_instruction _ _ _ _ _ _ _ _ _ _ _ At Read Step To).
Qed.

Lemma walk_jump rt hs code tick pc v target dst :
  decoded_at code pc [Jump None target] -> label_pc code target = Some dst ->
  walk rt hs code tick pc v [] (S tick) dst v.
Proof.
  intros Decode Next.
  exact (walk_single rt hs code tick pc v _ (Some target) v dst Decode eq_refl Next).
Qed.

Lemma walk_if rt hs code tick pc v c target dst :
  decoded_at code pc [Jump (Some c) target] -> label_pc code target = Some dst ->
  walk rt hs code tick pc v [] (S tick)
    (if condition_holds c (flags v) then dst else S pc) v.
Proof.
  intros Decode Next.
  refine (walk_single rt hs code tick pc v _
    (if condition_holds c (flags v) then Some target else None) v _ Decode eq_refl _).
  destruct (condition_holds c (flags v)); [exact Next|reflexivity].
Qed.

Definition offset_ops base dest delta :=
  [Lea (mkAddress base delta) dest; Ordinary (IBinary BCmp S64 (SImm 0) dest)].

Definition offset_value base delta v := wrap S64 (get_reg S64 base v + delta).

Lemma compared_word r v h :
  let z := get_reg S64 r v in
  flags (set_flags h (binary_flags BCmp S64 z (wrap S64 0)) v) ZF = (z =? 0).
Proof.
  intro z. change ((wrap S64 (z - 0) =? 0) = (z =? 0)).
  rewrite Z.sub_0_r, wrap_small by apply get_reg_range. reflexivity.
Qed.

Lemma test_offset rt hs tick pc base dest delta v :
  exists t, advances rt hs tick pc (offset_ops base dest delta) v t /\
    flags t ZF = (offset_value base delta v =? 0) /\
    get_reg S64 dest t = offset_value base delta v /\ bytes t = bytes v.
Proof.
  unfold offset_ops. eapply advance_cons; [reflexivity|].
  eapply advance_cons; [reflexivity|]. eexists. split; [reflexivity|].
  assert (Result : get_reg S64 dest
    (set_reg S64 dest (effective_address (mkAddress base delta) v) v) =
    offset_value base delta v).
  { rewrite get_set_reg_same by reflexivity. unfold effective_address. now rewrite wrap_wrap. }
  split; [|exact (conj Result eq_refl)]. rewrite <- Result. apply compared_word.
Qed.

Theorem walk_offset_test rt hs code tick pc v base dest delta target dst :
  decoded_at code pc (offset_ops base dest delta) ->
  decoded_at code (pc + 2) [Jump (Some CondE) target] ->
  label_pc code target = Some dst ->
  exists t, walk rt hs code tick pc v [] (tick + 3)
    (if offset_value base delta v =? 0 then dst else (pc + 3)%nat) t /\
    get_reg S64 dest t = offset_value base delta v /\ bytes t = bytes v.
Proof.
  intros Ops JumpTo Next.
  destruct (test_offset rt hs tick pc base dest delta v) as (t & Run & Zero & Result).
  assert (Quiet : Forall (fun op => forall u, payload_events op u = [])
    (offset_ops base dest delta)) by repeat constructor.
  pose proof (walk_advances _ _ _ _ _ _ _ _ Ops Quiet Run) as First.
  pose proof (walk_if rt hs code (tick+2)%nat _ t _ _ _ JumpTo Next) as Branch.
  cbn [condition_holds] in Branch. rewrite Zero in Branch.
  exists t. split; [|exact Result].
  replace (pc + 3)%nat with (S (pc + 2)) by lia.
  replace (tick + 3)%nat with (S (tick + 2)) by lia.
  exact (walk_before First Branch).
Qed.

(** ## Arguments for calls and jumps

    The emitter copies the new counter into a
    callee-saved register before a poll. A separate
    instruction supplies the location of the poll
    to the helper. Neither operation changes memory. *)

Lemma walk_assign rt hs code tick pc v src dst :
  decoded_at code pc [Ordinary (IMov S64 (SReg src) dst)] ->
  exists t, walk rt hs code tick pc v [] (S tick) (S pc) t /\
    bytes t = bytes v /\ get_reg S64 dst t = get_reg S64 src v.
Proof.
  intro Decode. exists (set_reg S64 dst (get_reg S64 src v) v). split.
  - exact (walk_single rt hs code tick pc v _ None _ _ Decode eq_refl eq_refl).
  - split; [reflexivity|]. rewrite get_set_reg_same by reflexivity. apply wrap_small, get_reg_range.
Qed.

Lemma walk_rip rt hs code tick pc v symbol r p :
  decoded_at code pc [Rip symbol r] ->
  symbol_address rt symbol = Some p ->
  exists t, walk rt hs code tick pc v [] (S tick) (S pc) t /\
    bytes t = bytes v /\ get_reg S64 r t = wrap S64 p /\
    forall q, q <> r -> get_reg S64 q t = get_reg S64 q v.
Proof.
  intros Decode Here. exists (set_reg S64 r p v). split.
  - refine (walk_single rt hs code tick pc v _ None _ _ Decode _ eq_refl).
    cbn [audit_step]. now rewrite Here.
  - split; [reflexivity|]. split.
    + apply get_set_reg_same. reflexivity.
    + intros q Other. now apply get_set_reg_other.
Qed.
