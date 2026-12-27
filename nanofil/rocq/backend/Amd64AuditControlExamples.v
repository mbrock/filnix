(** We audit a small loop with a branch on entry and
    a back edge. The first visit brings the input value
    of the accumulator. The loop body overwrites it, so
    the table must discard that fact at the loop header.

    The first pass of inference reaches the back edge
    after processing the header. We test that the checker
    rejects the unfinished table and accepts the result
    after a second pass. *)

From Stdlib Require Import List String Bool.
From Backend Require Import Asm Layout Amd64Word Amd64Machine Amd64Procedure
  Amd64LoopAttempt Amd64AuditDecode Amd64AuditControl.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## A single register fact

    A true entry means that the accumulator still has
    its input value. The transfer preserves that fact on
    jumps and forgets it on other instructions. *)

Definition sample_loop :=
  [label "start";label "body";ins0 "jz" [sym "done"];
   ins "mov" "q" [reg "rbx";reg "rax"];ins0 "jmp" [sym "body"];
   ins0 "unreachable" [];label "done";ins0 "ret" []].

Definition tracks_input (s : machine) known (v : machine) :=
  known = true -> get_reg S64 RAX v = get_reg S64 RAX s.

Definition drop_input (post pre : bool) := post || negb pre.

Definition track_transfer (_ : nat) (known : bool) (op : opcode) :=
  Some (match op with Jump _ _ => known | _ => false end).

Local Lemma track_weaker s a b v :
  tracks_input s a v -> drop_input a b = true -> tracks_input s b v.
Proof. unfold tracks_input. destruct a,b; intros; auto; discriminate. Qed.

Local Lemma track_preserved rt hs entry code s :
  transfer_preserves rt hs entry code s track_transfer (tracks_input s).
Proof.
  intros n pc v pre l op post dst t _ _ _ Known Transfer Step.
  unfold track_transfer in Transfer. injection Transfer as <-.
  destruct op; try solve [intro False; discriminate].
  cbn [audit_step] in Step. injection Step as _ <-. exact Known.
Qed.

(** ## A second visit

    The branch to the exit inherits the weaker fact at
    the header. The unsupported instruction after the
    unconditional jump never gets a table entry. *)

Definition sample_table :=
  [None;Some true;Some false;Some false;Some false;None;None;Some false].

Example one_pass_rejected :
  infer_control 1 sample_loop "start" true drop_input track_transfer andb = None.
Proof. vm_compute. reflexivity. Qed.

Example two_passes_accepted :
  infer_control 2 sample_loop "start" true drop_input track_transfer andb = Some sample_table.
Proof. vm_compute. reflexivity. Qed.

Example no_unsupported_visit rt hs s n pc v :
  arrives rt hs "start" sample_loop s n pc v ->
  pc <> 5 /\ (pc = 1 -> get_reg S64 RAX v = get_reg S64 RAX s).
Proof.
  intro Visit.
  destruct (infer_control_sound rt hs 2 "start" sample_loop s true
    drop_input track_transfer andb sample_table (tracks_input s)
    two_passes_accepted ltac:(intro; reflexivity) (track_weaker s)
    (track_preserved rt hs "start" sample_loop s) n pc v Visit)
    as (pre & Slot & Known & _).
  split.
  - intros ->. discriminate Slot.
  - intros ->. injection Slot as <-. exact (Known eq_refl).
Qed.

(** The checker requires both successors of a conditional
    branch. The modified procedure would let execution
    fall through to the unsupported instruction. *)
Example conditional_exit_rejected :
  let changed := firstn 4 sample_loop ++ ins0 "jnz" [sym "body"] :: skipn 5 sample_loop in
  infer_control 3 changed "start" true drop_input track_transfer andb = None.
Proof. vm_compute. reflexivity. Qed.

Example absent_target_rejected :
  let changed := [label "start";ins0 "jmp" [sym "missing"]] in
  infer_control 1 changed "start" true drop_input track_transfer andb = None.
Proof. vm_compute. reflexivity. Qed.
