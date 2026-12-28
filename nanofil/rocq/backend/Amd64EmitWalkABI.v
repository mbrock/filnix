(** A certificate gives us facts about the machine at every
    instruction that it reaches. We use those facts when running
    the instructions that set up a frame and prepare an error
    report. In particular, writes to the stack and thread record
    leave the caller's object data alone. *)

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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma known_at a code entry cx table w rt hs tick pc v k :
  abi_table a code entry cx table = true ->
  well_placed a w -> poll_contract a w rt ->
  arrives rt hs entry code (initial w) tick pc v ->
  nth_error table pc = Some (Some k) ->
  holds_all a w k v.
Proof.
  intros Checked Layout Poll Seen Row.
  pose proof (with_saves_preserves _ _ _ _ _ _ _ Layout
    (edge_safe a w rt hs entry code cx Layout Poll)) as Edges.
  destruct (control_sound rt hs entry code (initial w) starts weaker
    (abi_transfer a code cx) table (holds_all a w) Checked
    (starts_sound a w) (weaker_sound a w) Edges tick pc v Seen)
    as (pre & Slot & Known & Line).
  rewrite Row in Slot. now injection Slot as ->.
Qed.

Lemma known_input a w k v r input :
  holds_all a w k v ->
  known_reg (words k) r = Some (Origin input 0) ->
  get_reg S64 r v = get_reg S64 input (initial w).
Proof.
  intros (_ & Holds & _) Reg.
  rewrite (holds_reg _ _ _ Holds _ _ Reg).
  cbn [word_of]. rewrite Z.add_0_r. apply wrap_small, get_reg_range.
Qed.

Lemma auxiliary_memory op v t :
  auxiliary op = true -> instruction_effect v t op ->
  bytes t = bytes v \/
  exists addr width, touches op = Operand addr width Write /\
    forall x, x < effective_address addr v \/ effective_address addr v + width <= x ->
      bytes t x = bytes v x.
Proof.
  unfold instruction_effect.
  destruct (touches op) as [|addr width [|]| | |] eqn:Touch; intros Aux Effect.
  { left. apply Effect. }
  { left. apply Effect. }
  { right. exists addr,width. split; [reflexivity|apply Effect]. }
  all: unfold auxiliary in Aux; destruct op; try discriminate;
    rewrite Touch in Aux; discriminate.
Qed.


Lemma auxiliary_payload a code entry cx table w rt hs tick pc v l op act t :
  abi_table a code entry cx table = true ->
  well_placed a w -> poll_contract a w rt ->
  arrives rt hs entry code (initial w) tick pc v ->
  nth_error code pc = Some l -> audit_decode l = Some op ->
  auxiliary op = true ->
  audit_step rt (hs tick pc) op v = Some (act,t) ->
  same_payload w v -> same_payload w t.
Proof.
  intros Checked Layout Poll Seen At Decode Aux Step Before x Cell.
  rewrite <- (Before x Cell).
  destruct (decoded_instruction _ _ Decode) as (name & suffix & args & ->).
  rewrite <- (audit_decode_sound _ _ _ _ _ Decode) in Step.
  destruct (proj2 (abi_table_sound _ _ _ _ _ Checked w rt hs Layout Poll tick pc v Seen)
    name suffix args At) as [[other [stack [Got [_ [_ Effects]]]]] _].
  rewrite Decode in Got. injection Got as <-.
  destruct (auxiliary_memory _ _ _ Aux (proj1 (Effects _ _ Step)))
    as [Bytes|(addr & width & Touch & Away)].
  - now rewrite Bytes.
  - apply Away.
    pose proof (abi_table_areas _ _ _ _ _ Checked w rt hs Layout Poll
      _ _ _ _ _ _ _ _ _ _ Seen At Decode Touch) as Area.
    assert (~ (effective_address addr v <= x < effective_address addr v + width)).
    { intro Hit. apply (auxiliary_apart _ _ _ _ Aux Touch).
      exact (proj1 (payload_area _ _ _ _ _ _ _ _ Layout Area Cell Hit)). }
    lia.
Qed.

Theorem auxiliary_walk a code entry cx table w rt hs tick pc ops v t :
  abi_table a code entry cx table = true ->
  well_placed a w -> poll_contract a w rt ->
  arrives rt hs entry code (initial w) tick pc v ->
  decoded_at code pc ops ->
  Forall (fun op => auxiliary op = true) ops ->
  advances rt hs tick pc ops v t ->
  same_payload w v ->
  walk rt hs code tick pc v [] (tick + List.length ops) (pc + List.length ops) t /\
  same_payload w t.
Proof.
  intros Checked Layout Poll Seen Decode Aux Path Before.
  split.
  - eapply walk_advances; [exact Decode| |exact Path].
    apply Forall_forall. intros op Occurs u. apply auxiliary_silent.
    now apply (proj1 (Forall_forall _ _) Aux).
  - revert tick pc v Seen Decode Path Before.
    induction Aux as [|op ops OK More IH]; intros tick pc v Seen Decode Path Before.
    + cbn [advances] in Path. now subst t.
    + destruct Path as (u & Step & Rest).
      destruct (Decode 0%nat op eq_refl) as (l & At & Read). rewrite Nat.add_0_r in At.
      refine (IH _ _ _ _ (decoded_tail _ _ _ _ Decode) Rest _).
      * exact (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _
          (walk_silent rt hs code tick pc v l op u At Read Step (auxiliary_silent _ _ OK)) Seen).
      * eapply auxiliary_payload; eauto.
Qed.
