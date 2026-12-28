(** The checker already classifies the instructions
    that touch the stack or the thread record. When
    the caller maps both regions, every such operand
    has storage. This lets us prove progress for a
    whole sequence of saves and reloads. *)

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
  Amd64EmitWalkABI.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Record prepared_call a code entry w rt : Prop := {
  prepared_layout : well_placed a w;
  prepared_frame : frame_ready (stack_depth a) w;
  prepared_poll : poll_contract a w rt;
  prepared_certificate : exists cx table, abi_table a code entry cx table = true
}.

Lemma prepared_abi a code entry w rt hs tick pc v :
  prepared_call a code entry w rt ->
  arrives rt hs entry code (initial w) tick pc v ->
  intact a w v /\
  forall name suffix args, nth_error code pc = Some (Ins name suffix args) ->
    safe_attempt rt (hs tick pc) a w (Ins name suffix args) v /\
    forall target t, procedure_step rt (hs tick pc) (Ins name suffix args) v =
      Some (Stop (Returned target),t) -> restored a w target t.
Proof.
  intros [Layout Ready Poll (cx & table & Checked)].
  exact (abi_table_sound _ _ _ _ _ Checked w rt hs Layout Poll tick pc v).
Qed.

Lemma prepared_map a code entry w rt hs tick pc v :
  prepared_call a code entry w rt ->
  arrives rt hs entry code (initial w) tick pc v ->
  mapped v = mapped (initial w).
Proof.
  intros Ready Seen.
  exact (proj1 (keep_headers _ _ _ _ (proj1 (prepared_abi _ _ _ _ _ _ _ _ _ Ready Seen)))).
Qed.

Lemma prepared_op a code entry w rt hs tick pc v l op :
  prepared_call a code entry w rt ->
  arrives rt hs entry code (initial w) tick pc v ->
  nth_error code pc = Some l -> audit_decode l = Some op ->
  respects w v op /\
  (forall act t, audit_step rt (hs tick pc) op v = Some (act,t) ->
    instruction_effect v t op) /\
  (forall target t, audit_step rt (hs tick pc) op v = Some (Stop (Returned target),t) ->
     restored a w target t).
Proof.
  intros Ready Seen At Decode.
  destruct (decoded_instruction _ _ Decode) as (name & suffix & args & ->).
  destruct (proj2 (prepared_abi _ _ _ _ _ _ _ _ _ Ready Seen) name suffix args At)
    as [(other & stack & Got & [Callee _] & _ & Effects) Returns].
  rewrite Decode in Got. injection Got as <-.
  rewrite (audit_decode_sound rt _ _ _ v Decode) in Effects, Returns.
  split; [exact Callee|]. split; [|exact Returns].
  intros act t Step. exact (proj1 (Effects act t Step)).
Qed.

Definition local_area addr :=
  match area_of addr with Frame | Thread => true | _ => false end.

Lemma prepared_operand a code entry w rt hs tick pc v l op addr z need :
  prepared_call a code entry w rt ->
  arrives rt hs entry code (initial w) tick pc v ->
  nth_error code pc = Some l -> audit_decode l = Some op ->
  touches op = Operand addr (operand_size z) need ->
  local_area addr = true -> accessible z (effective_address addr v) v = true.
Proof.
  intros Call Seen At Decode Touch Local.
  pose proof (prepared_map _ _ _ _ _ _ _ _ _ Call Seen) as Map.
  destruct Call as [Layout Ready Poll (cx & table & Checked)].
  destruct (decoded_instruction _ _ Decode) as (name & suffix & args & ->).
  pose proof (abi_table_areas _ _ _ _ _ Checked w rt hs Layout Poll
    _ _ _ _ _ _ _ _ _ _ Seen At Decode Touch) as Area.
  unfold accessible. rewrite Map. apply all_mapped_spec.
  unfold local_area in Local. unfold operand_size in Area.
  destruct (area_of addr); try discriminate; cbn [in_area] in Area; intros i Range.
  - apply (stack_present _ _ Ready). lia.
  - apply (thread_present _ _ Ready). lia.
Qed.

(** ## Keeping the current contents

    A store to the stack can occur after a store to
    object data. The second store changes the frame
    and preserves the new data in the object. *)

Definition keeps_payload w v t :=
  forall x, payload_cell w x -> bytes t x = bytes v x.

Lemma payload_then w v t u :
  keeps_payload w v t -> keeps_payload w t u -> keeps_payload w v u.
Proof. intros First Second x Cell. now rewrite (Second _ Cell), (First _ Cell). Qed.

Lemma prepared_keeps a code entry w rt hs tick pc v l op act t :
  prepared_call a code entry w rt ->
  arrives rt hs entry code (initial w) tick pc v ->
  nth_error code pc = Some l -> audit_decode l = Some op ->
  auxiliary op = true -> audit_step rt (hs tick pc) op v = Some (act,t) ->
  keeps_payload w v t.
Proof.
  intros Call Seen At Decode Aux Step x Cell.
  destruct (prepared_op _ _ _ _ _ _ _ _ _ _ _ Call Seen At Decode) as (_ & Effects & _).
  destruct (auxiliary_memory _ _ _ Aux (Effects _ _ Step)) as [Bytes|(addr & width & Touch & Away)].
  - now rewrite Bytes.
  - apply Away. destruct Call as [Layout Ready Poll (cx & table & Checked)].
    destruct (decoded_instruction _ _ Decode) as (name & suffix & args & ->).
    pose proof (abi_table_areas _ _ _ _ _ Checked w rt hs Layout Poll
      _ _ _ _ _ _ _ _ _ _ Seen At Decode Touch) as Area.
    assert (~ (effective_address addr v <= x < effective_address addr v + width)).
    { intro Hit. apply (auxiliary_apart _ _ _ _ Aux Touch).
      exact (proj1 (payload_area _ _ _ _ _ _ _ _ Layout Area Cell Hit)). }
    lia.
Qed.

Lemma prepared_walk a code entry w rt hs tick pc ops v t :
  prepared_call a code entry w rt ->
  arrives rt hs entry code (initial w) tick pc v ->
  decoded_at code pc ops ->
  Forall (fun op => auxiliary op = true) ops ->
  advances rt hs tick pc ops v t ->
  walk rt hs code tick pc v [] (tick + List.length ops) (pc + List.length ops) t /\
  keeps_payload w v t.
Proof.
  intros Call Seen Decode Aux Path.
  split.
  - eapply walk_advances; [exact Decode| |exact Path].
    apply Forall_forall. intros op Occurs u. apply auxiliary_silent.
    now apply (proj1 (Forall_forall _ _) Aux).
  - revert tick pc v Seen Decode Path.
    induction Aux as [|op ops OK More IH]; intros tick pc v Seen Decode Path.
    + cbn [advances] in Path. subst t. now intros x Cell.
    + destruct Path as (u & Step & Rest).
      destruct (Decode 0%nat op eq_refl) as (l & At & Read). rewrite Nat.add_0_r in At.
      refine (payload_then _ _ u _ (prepared_keeps _ _ _ _ _ _ _ _ _ _ _ _ _
        Call Seen At Read OK Step) _).
      exact (IH _ _ _ (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _
        (walk_silent rt hs code tick pc v l op u At Read Step (auxiliary_silent _ _ OK)) Seen)
        (decoded_tail _ _ _ _ Decode) Rest).
Qed.
