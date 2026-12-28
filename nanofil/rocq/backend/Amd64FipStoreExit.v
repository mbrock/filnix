(** Some procedures finish by storing a constant through
    an argument pointer. We check the end of every return
    path for the store and the ordinary epilogue. The
    register facts must identify the address at the store
    as the incoming RDX plus a specified displacement.

    Other code in the body can include calls and branches.
    We make a claim about the last store and the returned
    word. Other permitted writes earlier in the procedure
    remain possible. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64AuditWorld Amd64AuditState Amd64AuditFacts
  Amd64AuditClaims Amd64AuditDecode Amd64AuditEffect Amd64AuditAccess Amd64AuditPermit
  Amd64FipStack Amd64FipCheck Amd64FipModel Amd64FipProfiles
  Amd64FipNested Amd64FipProtection Amd64FipEndpoint.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Checking the suffix

    We check the store itself, then the code that clears
    status, restores the base pointer and returns. A wide
    store uses RDX. Its preceding instruction has to put
    the requested literal in that register. *)

Definition clear_status := Ordinary (IBinary BXor S32 (SReg RAX) RAX).
Definition load_literal value := Ordinary (IMov S64 (SImm value) RDX).

Definition put_word (wide : bool) value :=
  if wide then Ordinary (IStore S64 RDX (mkAddress RAX 0))
  else Immediate S64 value (mkAddress RAX 0).

Definition loads_literal ls pc value :=
  match pc with
  | S j =>
      match local_opcode ls j with
      | Some (Ordinary (IMov S64 (SImm n) RDX)) => n =? value
      | _ => false
      end
  | O => false
  end.

Definition puts_literal ls pc value :=
  match local_opcode ls pc with
  | Some (Immediate S64 n (mkAddress RAX d)) => (n =? value) && (d =? 0)
  | Some (Ordinary (IStore S64 RDX (mkAddress RAX d))) => (d =? 0) && loads_literal ls pc value
  | _ => false
  end.

Definition store_exit_at ls tab offset value pc (k : knowledge) :=
  match pc with
  | S (S (S i)) =>
      match local_opcode ls (S i), local_opcode ls (S (S i)), nth_error tab i with
      | Some (Ordinary (IBinary BXor S32 (SReg RAX) RAX)),
        Some Leave, Some (Some row) =>
          puts_literal ls i value &&
          has_origin (Origin RDX offset) (known_reg (words row) RAX)
      | _,_,_ => false
      end
  | _ => false
  end.

Definition check_store_exit rounds file p offset value :=
  let tab := profile_table rounds file p in
  let ls := body_lines file in
  check_endpoints ls tab (store_exit_at ls tab offset value).

Lemma loads_literal_checked ls pc value :
  loads_literal ls pc value = true ->
  exists j, pc = S j /\ local_opcode ls j = Some (load_literal value).
Proof.
  destruct pc as [|j]; [discriminate|]. unfold loads_literal.
  destruct (local_opcode ls j) as [op|] eqn:Here; [|discriminate].
  destruct op; try discriminate. destruct i; try discriminate.
  destruct z; try discriminate. destruct a; try discriminate. destruct d; try discriminate.
  rewrite Z.eqb_eq. intros ->. exists j. split; [reflexivity|exact Here].
Qed.

Lemma puts_literal_checked ls i value :
  puts_literal ls i value = true ->
  exists wide, local_opcode ls i = Some (put_word wide value) /\
    (wide = true -> loads_literal ls i value = true).
Proof.
  unfold puts_literal. destruct (local_opcode ls i) as [op|] eqn:Here; [|discriminate].
  destruct op; try discriminate.
  - destruct i0; try discriminate. destruct z; try discriminate. destruct r; try discriminate.
    destruct a as [base d]. destruct base; try discriminate.
    rewrite andb_true_iff, Z.eqb_eq. intros [-> Load]. exists true. now split.
  - destruct z; try discriminate. destruct a as [base d]. destruct base; try discriminate.
    rewrite andb_true_iff, !Z.eqb_eq. intros [-> ->]. exists false. split; [reflexivity|discriminate].
Qed.

Lemma store_exit_checked ls tab offset value pc k :
  store_exit_at ls tab offset value pc k = true ->
  exists i row, pc = S (S (S i)) /\
    puts_literal ls i value = true /\
    local_opcode ls (S i) = Some clear_status /\
    local_opcode ls (S (S i)) = Some Leave /\
    nth_error tab i = Some (Some row) /\
    known_reg (words row) RAX = Some (Origin RDX offset).
Proof.
  unfold store_exit_at. destruct pc as [|[|[|i]]]; try discriminate.
  destruct (local_opcode ls (S i)) as [clear|] eqn:Clear; [|discriminate].
  destruct clear; try discriminate. destruct i0; try discriminate.
  destruct o; try discriminate. destruct z; try discriminate.
  destruct a; try discriminate. destruct r; try discriminate. destruct d; try discriminate.
  destruct (local_opcode ls (S (S i))) as [pop|] eqn:Pop; [|discriminate].
  destruct pop; try discriminate.
  destruct (nth_error tab i) as [[row|]|] eqn:Row; try discriminate.
  rewrite andb_true_iff, has_origin_eq.
  intros [Store Address]. exists i,row.
  exact (conj eq_refl (conj Store (conj Clear (conj Pop (conj Row Address))))).
Qed.

(** ## The effect on the machine

    A direct store extends the signed immediate to 64 bits.
    A register store writes the low 64 bits of the original
    literal. We recover the preceding move from control flow
    for the register case. *)

Lemma clear_status_step rt h v t :
  audit_step rt h clear_status v = Some (Continue None,t) ->
  bytes t = bytes v /\ mapped t = mapped v /\ get_reg S64 RAX t = 0.
Proof.
  cbn [audit_step clear_status step binary_writes binary_value source_value].
  rewrite Z.lxor_nilpotent. intro Step. injection Step as <-. repeat split.
Qed.

Lemma epilogue_result rt h g v s target t :
  audit_step rt h Leave v = Some (Continue None,s) ->
  audit_step rt g Return s = Some (Stop (Returned target),t) ->
  bytes t = bytes v /\ mapped t = mapped v /\ get_reg S64 RAX t = get_reg S64 RAX v.
Proof.
  cbn [audit_step]. destruct (accessible _ _ _); [|discriminate].
  intro Pop. injection Pop as <-. destruct (accessible _ _ _); [|discriminate].
  intro Done. injection Done as <- <-. repeat split.
Qed.

Lemma loads_literal_effect rounds area n file rt link p w pc v value :
  activation rounds area n file rt p w ->
  visiting file rt link n p w pc v ->
  loads_literal (body_lines file) pc value = true ->
  get_reg S64 RDX v = wrap S64 value.
Proof.
  intros Active Seen Load. destruct (loads_literal_checked _ _ _ Load) as (j & -> & Move).
  destruct (prior_opcode _ _ _ _ _ _ _ _ _ _ _ Active Seen Move) as (h & u & _ & Step).
  cbn [audit_step load_literal step source_value] in Step. injection Step as <-.
  rewrite get_set_reg_same by reflexivity. apply wrap_wrap.
Qed.

Definition stored_bits (wide : bool) value := if wide then wrap S64 value else value.

Lemma put_word_effect rt h wide value v t :
  (wide = true -> get_reg S64 RDX v = wrap S64 value) ->
  audit_step rt h (put_word wide value) v = Some (Continue None,t) ->
  accessible S64 (get_reg S64 RAX v) v = true /\
  mapped t = mapped v /\
  bytes t = write_at S64 (bytes v) (get_reg S64 RAX v) (stored_bits wide value).
Proof.
  intro Ready. destruct wide; cbn [audit_step put_word step stored_bits];
    unfold effective_address; cbn [address_base address_displacement];
    rewrite Z.add_0_r, wrap_small by apply get_reg_range.
  - rewrite (Ready eq_refl). destruct (accessible _ _ _) eqn:Check; [|discriminate].
    intros Step. injection Step as <-. repeat split.
  - destruct (_ && _) eqn:Check; [|discriminate].
    intros Step. injection Step as <-. apply andb_true_iff in Check as [Fits Yes].
    change (fits_signed S32 value = true) in Fits.
    pose proof (signed_at_of_fits _ _ Fits) as Sign. rewrite signed_at_wrap in Sign.
    rewrite Sign. split; [exact Yes|now split].
Qed.

(** ## A reusable result

    The store succeeded, so its operand was mapped and
    permitted. The return still has these properties.
    We also identify the precise instruction and the
    earlier state from which it wrote the word. *)

Definition posted_word a w x value t :=
  get_reg S64 RAX t = 0 /\ accessible S64 x t = true /\
  admitted_payload a w x 8 Write 1 /\
  read_at S64 (bytes t) x = wrap S64 value.

Definition setter_address s offset := word_of s (Origin RDX offset).

Lemma payload_store_seen rounds area n file rt link p w pc v wide value :
  activation rounds area n file rt p w ->
  select_profile file (profile_name p) = Some p ->
  visiting file rt link n p w pc v ->
  local_opcode (body_lines file) pc = Some (put_word wide value) ->
  admitted_payload (profile_bounds p) w (get_reg S64 RAX v) 8 Write 1.
Proof.
  intros [Checked Member Layout Poll] Selected Seen Insn.
  destruct (local_opcode_line _ _ _ Insn) as (name & suffix & args & At & Ordinary & Decode).
  pose proof (profile_safe _ _ _ _ _ _ _ _ _ _ _ _ Checked Selected Layout Poll
    (AtLevel _ _ _ _ _ _ _ _ Seen)) as Safe.
  destruct wide; pose proof (proj1 (profile_payload _ _ _ _ _ _ _ _ _ _ _ _ _ _ (mkAddress RAX 0) 8 Write
    (fun _ => false) Safe At Ordinary Decode eq_refl eq_refl)) as Grant;
    unfold effective_address in Grant; cbn [address_base address_displacement] in Grant;
    rewrite Z.add_0_r, wrap_small in Grant by apply get_reg_range; exact Grant.
Qed.

Theorem execution_store_exit rounds area n file rt link p w offset value target t :
  activation rounds area n file rt p w ->
  select_profile file (profile_name p) = Some p ->
  check_store_exit rounds file p offset value = true ->
  execution (image file) rt link (S n) (profile_name p) (initial w) target t ->
  let x := setter_address (initial w) offset in
  posted_word (profile_bounds p) w x value t /\
  exists i v wide, visiting file rt link n p w i v /\
    local_opcode (body_lines file) i = Some (put_word wide value) /\
    (wide = true -> get_reg S64 RDX v = wrap S64 value) /\
    get_reg S64 RAX v = x /\
    bytes t = write_at S64 (bytes v) x (stored_bits wide value).
Proof.
  intros Active Found Summary Done x.
  destruct (execution_endpoint _ _ _ _ _ _ _ _ _ _ _ Active Summary Done)
    as (pc & k & v & h & Seen & Test & _ & Return).
  destruct (store_exit_checked _ _ _ _ _ _ Test)
    as (i & row & -> & Put & Clear & Pop & Recorded & Origin).
  destruct (prior_opcode _ _ _ _ _ _ _ _ _ _ _ Active Seen Pop) as (g & u & Left & Leave).
  destruct (prior_opcode _ _ _ _ _ _ _ _ _ _ _ Active Left Clear) as (f & z & Zero & Cleared).
  destruct (puts_literal_checked _ _ _ Put) as (wide & Store & Load).
  destruct (prior_opcode _ _ _ _ _ _ _ _ _ _ _ Active Zero Store) as (e & s & Prior & Step).
  destruct (visiting_facts _ _ _ _ _ _ _ _ _ _ Active Prior) as (q & [At _] & [_ [Known _]] & _).
  rewrite Recorded in At. injection At as <-.
  pose proof (holds_reg _ _ _ Known _ _ Origin) as Address. change (get_reg S64 RAX s = x) in Address.
  assert (Ready : wide = true -> get_reg S64 RDX s = wrap S64 value).
  { intro Wide. exact (loads_literal_effect _ _ _ _ _ _ _ _ _ _ _ Active Prior (Load Wide)). }
  destruct (put_word_effect _ _ _ _ _ _ Ready Step) as (Mapped & MapStore & Written).
  destruct (clear_status_step _ _ _ _ Cleared) as (Same & MapClear & Status).
  destruct (epilogue_result _ _ _ _ _ _ _ Leave Return) as (Live & MapEnd & Result).
  pose proof (payload_store_seen _ _ _ _ _ _ _ _ _ _ _ _ Active Found Prior Store) as Grant.
  rewrite Address in Written, Mapped, Grant.
  assert (Final : bytes t = write_at S64 (bytes s) x (stored_bits wide value)) by congruence.
  split.
  - split; [congruence|]. split.
    + unfold accessible in *. now rewrite MapEnd, MapClear, MapStore.
    + split; [exact Grant|]. rewrite Final, read_write_at_same.
      destruct wide; [apply wrap_wrap|reflexivity].
  - exists i,s,wide. exact (conj Prior (conj Store (conj Ready (conj Address Final)))).
Qed.
