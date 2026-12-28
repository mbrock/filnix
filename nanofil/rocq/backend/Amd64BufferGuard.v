(** We run a buffer function from its public entry to the
    first access or to the failure handler. We derive the
    branch from the caller's pointer and object headers.
    Neither path has touched object data at the destination. *)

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
  Amd64AuditABIRun Amd64AuditArea Amd64ReadbackCheck Amd64ByteDenial Amd64EmitWalk.
From Backend Require Import Amd64EmitWalkABI Amd64ByteFamily Amd64PatchBody
  Amd64PatchCode Amd64PatchEntry Amd64PatchPath Amd64EmitBuffer Amd64BufferCaller.
From Backend Require Import Amd64NativeHeap Amd64Access Amd64EmitSpan
  Amd64EmitPair Amd64BufferEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition after_guard n := (buffer_pc + List.length (buffer_guard n))%nat.
Definition report_pc n body :=
  (List.length patch_prefix + List.length (buffer_main n body) +
   List.length (patch_gap n))%nat.

Lemma no_labels_skip body target :
  symbolic_labels body = [] -> skips_label target body = true.
Proof.
  induction body as [|l body IH]; [reflexivity|].
  destruct l as [[|]| | |]; try discriminate; intro Empty;
    change (skips_label target body = true); now apply IH.
Qed.

Lemma buffer_unique n body :
  symbolic_labels body = [] -> unique_labels (buffer_code n body) = true.
Proof.
  intro Empty. apply unique_labels_spec. unfold buffer_code.
  rewrite !symbolic_labels_app, Empty.
  match goal with
  | |- NoDup ?xs => exact (NoDup_nodup string_dec xs)
  end.
Qed.

Lemma buffer_guard_quiet cx n :
  0 < n < 2 ^ 31 -> Forall quiet_line (access_check cx (patch_kind n)).
Proof.
  intro Size. repeat constructor; intro v; try reflexivity.
  assert (Decode : audit_decode (ins "sub" "q" [imm n; reg "rdx"]) =
    Some (Ordinary (IBinary BSub S64 (SImm n) RDX))).
  { lazy -[immediate_fits fits_signed].
    assert (Fits : immediate_fits S64 n = true).
    { change ((-2147483648 <=? n) && (n <? 2147483648) = true).
      rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. lia. }
    now rewrite Fits. }
  change (ck_size (patch_kind n)) with n. now rewrite Decode.
Qed.


Lemma guard_quiet n :
  0 < n < 2 ^ 31 -> Forall quiet_line (buffer_guard n).
Proof. exact (buffer_guard_quiet patch_cx n). Qed.

Lemma buffer_guard_decides a cx n w u :
  0 < n < 2 ^ 31 -> well_placed a w -> In RCX (root_registers a) ->
  intact a w u ->
  get_reg S64 RAX u = buffer_base w ->
  get_reg S64 RCX u = root_word w RCX ->
  exists pass, access_decision (buffer_check n w) = Some pass /\
    decides (access_check cx (patch_kind n)) u (check_fail_label cx (patch_kind n)) pass.
Proof.
  intros Size Layout Root Safe Addr Lower.
  pose proof (headers_at_operand _ _ _ _ _ _ (intact_headers _ _ _ Layout Safe)
    (entry_roots _ _ Layout RCX Root) eq_refl eq_refl Lower) as Input.
  refine (guard_decides cx u _ _ _ _ None n Write 1 _ Input Addr Lower I).
  unfold supported_check. lia.
Qed.

Lemma buffer_decides n w u :
  0 < n < 2 ^ 31 -> well_placed patch_bounds_abi w ->
  holds_all patch_bounds_abi w patch_ready u ->
  exists pass, access_decision (buffer_check n w) = Some pass /\
    decides (buffer_guard n) u (patch_failure n) pass.
Proof.
  intros Size Layout Known.
  exact (buffer_guard_decides _ patch_cx _ _ _ Size Layout (or_introl eq_refl) (proj1 Known)
    (known_input _ _ _ _ RAX RDX Known eq_refl) (known_input _ _ _ _ RCX RCX Known eq_refl)).
Qed.

Lemma ready_registers w u v :
  well_placed patch_bounds_abi w ->
  holds_all patch_bounds_abi w patch_ready u ->
  check_keeps u v ->
  byte_frame w v /\
  get_reg S64 R10 v = buffer_base w /\
  get_reg S64 RAX v = buffer_base w /\
  get_reg S64 RCX v = get_reg S64 RCX (initial w).
Proof.
  intros Layout Known (Bytes & Map & Reg).
  split.
  - split.
    + rewrite Map. exact (proj1 (keep_headers _ _ _ _ (proj1 Known))).
    + pose proof (holds_reg _ _ _ (proj1 (proj2 Known))
        RBP (Origin RSP (-8)) eq_refl) as Frame.
      unfold get_reg. rewrite Reg by discriminate. fold (get_reg S64 RBP u). rewrite Frame.
      cbn [word_of]. fold (sp w).
      destruct (byte_stack_range _ Layout). rewrite wrap_small by lia. lia.
  - unfold get_reg. rewrite !Reg by discriminate.
    exact (conj (known_input _ _ _ _ R10 RDX Known eq_refl)
      (conj (known_input _ _ _ _ RAX RDX Known eq_refl)
            (known_input _ _ _ _ RCX RCX Known eq_refl))).
Qed.


(** ## Two destinations

    Every check failure jumps over the complete body and
    the normal return. A successful check leaves the base
    address in a register that the body can use repeatedly. *)

Theorem buffer_branch n body rows w rt hs pass :
  let code := buffer_code n body in
  0 < n < 2 ^ 31 -> symbolic_labels body = [] ->
  abi_table patch_bounds_abi code patch_entry patch_cx (buffer_table n rows) = true ->
  well_placed patch_bounds_abi w -> frame_ready 72 w ->
  poll_contract patch_bounds_abi w rt ->
  access_decision (buffer_check n w) = Some pass ->
  exists tick v, walk rt hs code 0 5 (initial w) [] tick
    (if pass then after_guard n else report_pc n body) v /\
    same_payload w v /\ byte_frame w v /\
    get_reg S64 R10 v = buffer_base w /\
    get_reg S64 RAX v = buffer_base w /\
    get_reg S64 RCX v = get_reg S64 RCX (initial w).
Proof.
  intros code Size Plain Checked Layout Ready Poll Decision.
  destruct (buffer_enter n body rows w rt hs Checked Layout Ready Poll)
    as (u & Front & Before & Known).
  destruct (buffer_decides n w u Size Layout Known) as (p & Result & Guard).
  rewrite Decision in Result. injection Result as <-.
  destruct (walk_guard rt hs code 10 buffer_pc u patch_cx None n Write 1
    (patch_failure n) pass (report_pc n body)
    (placed_instructions _ _ _ (buffer_position _ _)) (guard_quiet _ Size)
    Guard (buffer_failure _ _ (no_labels_skip _ _ Plain))) as (tick & v & Kept & Path).
  exists tick,v. split.
  - exact (walk_join _ _ _ _ _ _ _ _ _ _ _ _ _ _ Front Path).
  - split; [|exact (ready_registers _ _ _ Layout Known Kept)].
    intros x Cell. rewrite (proj1 Kept). now apply Before.
Qed.
