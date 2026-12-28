(** A caller may test the return status, reload the
    argument and check it again before reading the word.
    We certify a sequence without memory writes from the
    call to the load. At the load we compare the address
    with the one from the setter's contract. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64AuditWorld Amd64AuditState Amd64AuditFacts
  Amd64AuditClaims Amd64AuditAccess Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditEffect Amd64AuditEffectProof Amd64AuditRegisters Amd64FipStack
  Amd64FipCheck Amd64FipModel Amd64FipProfiles Amd64FipEndpoint
  Amd64FipStoreExit Amd64FipStoreCall.
Import ListNotations.
Local Open Scope nat_scope.

(** ## Keeping the stored word

    A comparison or a load can take a fault or branch
    away from the sequence. If execution reaches its end,
    each instruction must have continued to the next line.
    We recover the visits in reverse order. *)

Definition no_write op :=
  match touches op with
  | Registers | Operand _ _ Read | IndexedRead _ _ => true
  | _ => false
  end.

Lemma no_write_sound rt h op v t :
  no_write op = true -> audit_step rt h op v = Some (Continue None,t) ->
  mapped t = mapped v /\ bytes t = bytes v.
Proof.
  intros Test Step. pose proof (audit_effect _ _ _ _ _ _ Step) as Effect.
  unfold no_write in Test. unfold instruction_effect in Effect.
  destruct (touches op) as [|a n [|]| | |]; try discriminate.
  - exact Effect.
  - exact (proj2 Effect).
  - exact (proj2 Effect).
Qed.

Fixpoint checked_steps ls start count (test : opcode -> bool) :=
  match count with
  | O => true
  | S k => checked_steps ls start k test &&
      match local_opcode ls (start + k) with
      | Some op => test op
      | None => false
      end
  end.

Lemma checked_steps_sound {A : Type} (observe : machine -> A)
    rounds area n file rt link p w pc count test t :
  (forall h op u v, test op = true ->
     audit_step rt h op u = Some (Continue None,v) -> observe v = observe u) ->
  activation rounds area n file rt p w ->
  checked_steps (body_lines file) pc count test = true ->
  visiting file rt link n p w (pc + count) t ->
  exists v, visiting file rt link n p w pc v /\ observe t = observe v.
Proof.
  intros Sound Active. revert t. induction count as [|k IH]; intros t Test Seen.
  - rewrite Nat.add_0_r in Seen. exists t. now split.
  - cbn [checked_steps] in Test. apply andb_true_iff in Test as [Earlier Current].
    destruct (local_opcode _ _) as [op|] eqn:Here; [|discriminate].
    rewrite Nat.add_succ_r in Seen.
    destruct (prior_opcode _ _ _ _ _ _ _ _ _ _ _ Active Seen Here) as (h & u & Prior & Step).
    rewrite (Sound _ _ _ _ Current Step). exact (IH u Earlier Prior).
Qed.

Definition no_writes ls start count := checked_steps ls start count no_write.

Lemma no_writes_sound rounds area n file rt link p w pc count t :
  activation rounds area n file rt p w ->
  no_writes (body_lines file) pc count = true ->
  visiting file rt link n p w (pc + count) t ->
  exists v, visiting file rt link n p w pc v /\ mapped t = mapped v /\ bytes t = bytes v.
Proof.
  intros Active Test Seen.
  assert (Kept : forall h op u v, no_write op = true ->
    audit_step rt h op u = Some (Continue None,v) -> (mapped v,bytes v) = (mapped u,bytes u)).
  { intros h op u v Check Done.
    destruct (no_write_sound _ _ _ _ _ Check Done) as [Map Same]. now rewrite Map, Same. }
  destruct (checked_steps_sound (fun s => (mapped s,bytes s)) _ _ _ _ _ _ _ _ _ _ _ _
    Kept Active Test Seen) as (v & Before & Eq).
  injection Eq as Map Same. exists v. now repeat split.
Qed.

(** ## Matching a load to the setter

    The caller passes the original RDX at the call.
    The setter's displacement gives the effective address
    that the later load must use. We check the actual
    register origins in both rows of the caller's table. *)

Definition reload_at rounds file p pc offset dst :=
  match local_opcode (body_lines file) pc, nth_error (profile_table rounds file p) pc with
  | Some (Ordinary (ILoad S64 addr reg)), Some (Some k) =>
      gpr_eqb reg dst && has_origin (Origin RDX offset) (address_origin (words k) addr)
  | _,_ => false
  end.

Lemma reload_address rounds area n file rt link p w pc v offset dst :
  activation rounds area n file rt p w -> visiting file rt link n p w pc v ->
  reload_at rounds file p pc offset dst = true ->
  exists addr, local_opcode (body_lines file) pc = Some (Ordinary (ILoad S64 addr dst)) /\
    effective_address addr v = setter_address (initial w) offset.
Proof.
  intros Active Seen.
  destruct (visiting_facts _ _ _ _ _ _ _ _ _ _ Active Seen)
    as (k & [At _] & [_ [Known _]] & _).
  unfold reload_at. rewrite At.
  destruct (local_opcode _ _) as [op|] eqn:Line; [|discriminate].
  destruct op; try discriminate. destruct i; try discriminate. destruct z; try discriminate.
  rewrite andb_true_iff, gpr_eqb_eq, has_origin_eq.
  intros [-> Same]. exists a. split; [reflexivity|].
  exact (address_origin_sound _ _ _ _ _ Known Same).
Qed.

Definition reads_setter rounds file p pc count offset dst :=
  forwards_rdx rounds file p pc &&
  no_writes (body_lines file) (S pc) count &&
  reload_at rounds file p (S pc + count) offset dst.

Definition loaded_from rt ls pc v dst x value :=
  exists name suffix args addr,
    nth_error ls pc = Some (Ins name suffix args) /\
    audit_decode (Ins name suffix args) = Some (Ordinary (ILoad S64 addr dst)) /\
    effective_address addr v = x /\
    forall h, exists t,
      procedure_step rt h (Ins name suffix args) v = Some (Continue None,t) /\
      get_reg S64 dst t = wrap S64 (signed_at S32 value).

Theorem setter_read rounds area n file rt link p w pc count v callee offset value dst :
  activation rounds area n file rt p w ->
  calls_setter rounds file pc callee offset value ->
  reads_setter rounds file p pc count offset dst = true ->
  visiting file rt link n p w (S pc + count) v ->
  let x := setter_address (initial w) offset in
  admitted_payload (profile_bounds p) w x 8 Read 1 /\
  read_at S64 (bytes v) x = wrap S64 (signed_at S32 value) /\
  loaded_from rt (body_lines file) (S pc + count) v dst x value.
Proof.
  intros Active Setter Check Seen x. unfold reads_setter in Check.
  rewrite !andb_true_iff in Check. destruct Check as [[Forward Quiet] Read].
  destruct (no_writes_sound _ _ _ _ _ _ _ _ _ _ _ Active Quiet Seen)
    as (u & Prior & Map & Live).
  pose proof (posted_at_input _ _ _ _ _ _ _ _ _ _ _ _ _ Active Setter Forward Prior) as Posted.
  pose proof (posted_read _ _ _ _ _ (proj2 (active_layout _ _ _ _ _ _ _ Active)) Posted) as Grant.
  destruct Posted as (_ & Accessible & _ & Word).
  destruct (reload_address _ _ _ _ _ _ _ _ _ _ _ _ Active Seen Read) as (addr & Line & Same).
  destruct (local_opcode_line _ _ _ Line) as (name & suffix & args & Here & _ & Decode).
  split; [exact Grant|]. split; [rewrite Live; exact Word|].
  exists name,suffix,args,addr. split; [exact Here|]. split; [exact Decode|]. split; [exact Same|].
  intros h. rewrite (audit_decode_sound rt h _ _ _ Decode).
  cbn [audit_step step]. rewrite Same, Live, Word.
  assert (Mapped : accessible S64 (setter_address (initial w) offset) v = true).
  { unfold accessible. now rewrite Map. }
  rewrite Mapped. eexists. split; [reflexivity|].
  rewrite get_set_reg_same by reflexivity. apply wrap_wrap.
Qed.
