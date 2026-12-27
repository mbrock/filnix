(** We combine two certificates for the same assembly.
    The first proves the calling convention and memory
    safety, and supplies the origins of the address
    registers. The second follows the word that a store
    writes and the byte that a load selects from it.

    The certificates can come from independent sources.
    We check both sets of rows against the actual code
    and use both conclusions at the same machine state. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Procedure Amd64LoopAttempt Amd64AuditWorld Amd64AuditState Amd64AuditFacts
  Amd64AuditClaims Amd64AuditDecode Amd64AuditRegisters Amd64AuditEffect
  Amd64AuditPermit Amd64AuditAccess Amd64AuditCheck Amd64Location Amd64Readback
  Amd64ReadbackCheck Amd64ReadbackStep Amd64AuditRun Amd64AuditABIRun
  Amd64AuditArea Amd64AuditControl Amd64AuditLast Amd64ProcedureLoop.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition check_readback a code entry cx q value table phases :=
  abi_table a code entry cx table &&
  ((0 <=? rb_offset q) && (rb_offset q <? 8)) &&
  match readback_word q code with
  | Some actual =>
      (actual =? value) &&
      check_control code entry Waiting phase_eqb (readback_transfer q table) phases
  | None => false
  end.

Definition readback_spec a code entry q value :=
  forall w rt hs, well_placed a w -> poll_contract a w rt ->
  forall tick pc v name suffix args,
    arrives rt hs entry code (initial w) tick pc v ->
    nth_error code pc = Some (Ins name suffix args) ->
    exists pre op post,
      audit_decode (Ins name suffix args) = Some op /\
      phase_holds a q w value pre v /\
      readback_row q w value v pre op post /\
      readback_attempt a q w value v pre op /\
      forall act t, procedure_step rt (hs tick pc) (Ins name suffix args) v = Some (act,t) ->
        phase_holds a q w value post t /\
        forall target, act = Stop (Returned target) -> readback_result a q w value t.

(** ## One control edge

    We look up the safety facts before executing this
    instruction. If the machine continues, the destination
    row must describe the resulting state. *)

Lemma readback_permitted a code entry w rt hs tick pc v l op :
  procedure_abi a code entry -> well_placed a w -> poll_contract a w rt ->
  arrives rt hs entry code (initial w) tick pc v ->
  nth_error code pc = Some l -> audit_decode l = Some op ->
  exists stack, permitted a w v op stack.
Proof.
  intros Safe Layout Poll Seen At Decode. destruct l as [| |name suffix args|]; try discriminate.
  destruct (proj2 (Safe w rt hs Layout Poll tick pc v Seen) name suffix args At)
    as [[other [stack [Got [Allowed _]]]] _].
  rewrite Decode in Got. injection Got as <-. now exists stack.
Qed.

Record readback_facts a code entry table : Prop := {
  rb_procedure : procedure_abi a code entry;
  rb_origins : location_table a code entry table;
  rb_regions : area_safe a code entry
}.

Lemma readback_abi a code entry cx table :
  abi_table a code entry cx table = true -> readback_facts a code entry table.
Proof.
  intro Checked. constructor.
  - exact (abi_table_sound _ _ _ _ _ Checked).
  - exact (abi_location_table _ _ _ _ _ Checked).
  - exact (abi_table_areas _ _ _ _ _ Checked).
Qed.

Lemma readback_at a code entry w rt hs q value table tick pc v pre l op post :
  readback_facts a code entry table ->
  well_placed a w -> poll_contract a w rt ->
  0 <= rb_offset q < 8 -> readback_word q code = Some value ->
  arrives rt hs entry code (initial w) tick pc v ->
  nth_error code pc = Some l -> audit_decode l = Some op ->
  phase_holds a q w value pre v ->
  readback_transfer q table pc pre op = Some post ->
  readback_row q w value v pre op post /\
  forall act t, audit_step rt (hs tick pc) op v = Some (act,t) ->
    phase_holds a q w value post t.
Proof.
  intros [Safe Rows Regions] Layout Poll Range Word Seen At Decode Known Transfer.
  destruct (readback_permitted _ _ _ _ _ _ _ _ _ _ _ Safe Layout Poll Seen At Decode)
    as [stack Permit].
  assert (Targets : rb_targets q table pc w v).
  { intros addr d. exact (rb_target_sound _ _ _ _ _ _ _ _ _ _ _ _ _ Rows Layout Poll Seen). }
  assert (Literal : pc = rb_literal q -> encoded_word op = Some value).
  { intro Eq. subst pc. exact (encoded_here _ _ _ _ _ Word At Decode). }
  pose proof (readback_transfer_row _ _ _ _ _ _ _ _ _ _ Range Targets Literal Known Transfer)
    as Row.
  assert (Areas : rb_areas a w v op).
  { destruct l as [| |name suffix args|]; try discriminate.
    intros addr n need. exact (Regions _ _ _ Layout Poll _ _ _ _ _ _ _ _ _ _ Seen At Decode). }
  split; [exact Row|]. intros act t.
  exact (readback_row_step _ _ _ _ _ _ _ _ _ _ _ _ _ Range Layout Row Known Permit Areas).
Qed.

Lemma readback_edges a code entry w rt hs q value table :
  readback_facts a code entry table ->
  well_placed a w -> poll_contract a w rt ->
  0 <= rb_offset q < 8 -> readback_word q code = Some value ->
  transfer_preserves rt hs entry code (initial w)
    (readback_transfer q table) (phase_holds a q w value).
Proof.
  intros Facts Layout Poll Range Word.
  intros tick pc v pre l op post dst t Seen At Decode Known Transfer Step.
  destruct (readback_at a code entry w rt hs q value table tick pc v pre l op post
    Facts Layout Poll Range Word Seen At Decode Known Transfer) as [_ Next].
  exact (Next _ _ Step).
Qed.

(** ## Every attempt from the entry

    Control induction follows every predecessor of a row.
    The return instruction can be reached only in the phase
    where the bytes, result and status have all been established. *)

Theorem readback_sound a code entry cx q value table phases :
  check_readback a code entry cx q value table phases = true ->
  procedure_abi a code entry /\ readback_spec a code entry q value.
Proof.
  unfold check_readback. rewrite !andb_true_iff, Z.leb_le, Z.ltb_lt.
  destruct (readback_word q code) as [actual|] eqn:Word; [|intros [_ Bad]; discriminate].
  rewrite andb_true_iff, Z.eqb_eq. intros [[Checked Range] [-> History]].
  pose proof (readback_abi _ _ _ _ _ Checked) as Facts.
  split; [exact (rb_procedure _ _ _ _ Facts)|].
  intros w rt hs Layout Poll tick pc v name suffix args Seen At.
  pose proof (readback_edges a code entry w rt hs q value table Facts Layout Poll Range Word) as Edges.
  destruct (control_instruction rt hs entry code (initial w) Waiting phase_eqb
    (readback_transfer q table) phases (phase_holds a q w value)
    History I (phase_weaker a q w value) Edges tick pc v name suffix args Seen At)
    as (pre & op & post & _ & Known & Decode & Transfer & Same).
  destruct (readback_at a code entry w rt hs q value table tick pc v pre _ op post
    Facts Layout Poll Range Word Seen At Decode Known Transfer) as [Row Next].
  exists pre,op,post. split; [exact Decode|]. split; [exact Known|].
  split; [exact Row|]. split; [exact (readback_before _ _ _ _ _ _ _ _ Range Row Known)|].
  intros act t Step. rewrite Same in Step. pose proof (Next _ _ Step) as After.
  split; [exact After|]. intros target ReturnTo. subst act.
  destruct (audit_ret _ _ _ _ _ _ Step) as [-> _].
  now apply readback_return in Row as ->.
Qed.

Corollary readback_payload a code entry q value w rt hs tick pc v
    name suffix args op addr width need :
  readback_spec a code entry q value -> well_placed a w -> poll_contract a w rt ->
  arrives rt hs entry code (initial w) tick pc v ->
  nth_error code pc = Some (Ins name suffix args) ->
  audit_decode (Ins name suffix args) = Some op ->
  touches op = Operand addr width need -> area_of addr = Payload ->
  match need with
  | Write => width = 8 /\ effective_address addr v = rb_base q w
  | Read =>
      width = 1 /\ effective_address addr v = rb_base q w + rb_offset q /\
      word_written a q w value v /\
      read_at S8 (bytes v) (effective_address addr v) = rb_byte q value
  end.
Proof.
  intros Spec Layout Poll Seen At Decode Touch Area.
  destruct (Spec w rt hs Layout Poll tick pc v name suffix args Seen At)
    as (pre & found & post & Found & _ & _ & Attempt & _).
  rewrite Decode in Found. injection Found as <-.
  unfold readback_attempt in Attempt. rewrite Touch in Attempt.
  specialize (Attempt Area). destruct need; exact (proj2 Attempt).
Qed.

Corollary readback_returns a code entry q value w rt hs fuel target t trace :
  readback_spec a code entry q value -> well_placed a w -> poll_contract a w rt ->
  run_loop fuel rt hs entry code (initial w) = Some (Returned target,t,trace) ->
  readback_result a q w value t.
Proof.
  intros Spec Layout Poll Run.
  destruct (run_loop_last _ _ _ _ _ _ _ _ _ Run)
    as (prefix & pc & v & name & suffix & args & _ & Seen & At & Step).
  destruct (Spec w rt hs Layout Poll _ _ _ _ _ _ Seen At)
    as (pre & op & post & _ & _ & _ & _ & Effect).
  exact (proj2 (Effect _ _ Step) target eq_refl).
Qed.
