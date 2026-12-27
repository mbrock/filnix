(** We run the emitted procedure with a real array
    and a separate [[box]]. We observe a normal return,
    a jump to the access reporter and a missing byte
    at each of the four possible data reads.

    We count both the instruction visits and the
    positions in the assembly file. The count reveals
    which path the machine took through the lookup. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt Amd64PointerReadAttemptState
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditIncoming
  Amd64AuditBlocked Amd64AuditDerefExamples Amd64AuditDerefCaller Amd64AuditDerefAuthority.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Returning or reporting a rejected read

    Both representations of the target return the same
    word. The reporter records the offending address,
    the lower bound and the descriptor of the check. *)

Definition follow_outcome hs form dead address :=
  let s := follow_machine form dead address 0 in
  match run_loop 100 follow_runtime hs follow_entry follow_file s with
  | Some (Returned target,t,trace) =>
      Some (true,target,get_reg S64 RDX t,get_reg S64 RSP t,List.length trace)
  | Some (AccessFailure,t,trace) =>
      Some (false,get_reg S64 RDI t,get_reg S64 RSI t,get_reg S64 RDX t,List.length trace)
  | _ => None
  end.

Example follow_returns hs :
  follow_outcome hs Unboxed false 12288 = Some (true,24576,91,4112,50%nat) /\
  follow_outcome hs Boxed false 12288 = Some (true,24576,91,4112,53%nat).
Proof. vm_compute. now split. Qed.

Example follow_missing_lower hs :
  follow_outcome hs NoArray false 12288 = Some (false,12288,0,49216,45%nat) /\
  follow_outcome hs Cleared false 12288 = Some (false,12288,0,49216,49%nat).
Proof. vm_compute. now split. Qed.

Example follow_freed hs :
  follow_outcome hs Unboxed true 12288 = Some (false,12288,12288,49216,56%nat).
Proof. vm_compute. reflexivity. Qed.

(** The address 8192 points to mapped memory, but it
    belongs to the source object. The address 12289
    points inside the target and leaves only seven
    bytes available. Both fail the second check. *)

Example follow_bad_address hs :
  follow_outcome hs Boxed false 8192 = Some (false,8192,12288,49216,54%nat) /\
  follow_outcome hs Boxed false 12289 = Some (false,12289,12288,49216,59%nat).
Proof. vm_compute. now split. Qed.

(** ## Removing one mapped byte

    In each run we remove the last byte of a word.
    The search returns the instruction count and
    the exact position of the blocked read. *)

Inductive follow_read := ArrayRead | BoxRead | AddressRead | TargetRead.

Definition missing_byte part :=
  match part with
  | ArrayRead => 16391
  | BoxRead => 20495
  | AddressRead => 8199
  | TargetRead => 12295
  end.

Local Open Scope nat_scope.

Definition fault_tick part :=
  match part with
  | ArrayRead => 27 | BoxRead => 31 | AddressRead => 33 | TargetRead => 48
  end.

Definition fault_position part :=
  match part with
  | ArrayRead => 33 | BoxRead => 37 | AddressRead => 42 | TargetRead => 57
  end.

Definition fault_line part :=
  match part with
  | ArrayRead => read_instruction ArrayPart
  | BoxRead => read_instruction BoxPart
  | AddressRead => read_instruction AddressPart
  | TargetRead => last_read
  end.

Definition fault_address part v :=
  match part with
  | ArrayRead => read_operand ArrayPart v
  | BoxRead => read_operand BoxPart v
  | AddressRead | TargetRead => get_reg S64 RAX v
  end.

Lemma follow_faults hs part :
  first_blocked 100 follow_runtime hs follow_entry follow_file
    (follow_machine Boxed false 12288 (missing_byte part)) =
  Some (fault_tick part,fault_position part).
Proof. destruct part; vm_compute; reflexivity. Qed.

Lemma fault_line_at part :
  nth_error follow_file (fault_position part) = Some (fault_line part).
Proof. destruct part; vm_compute; reflexivity. Qed.

Lemma read_failed rt h part v :
  procedure_step rt h (fault_line part) v = None ->
  accessible S64 (fault_address part v) v = false.
Proof.
  destruct part; cbn [fault_line fault_address];
    try (rewrite read_instruction_step; unfold pointer_word_step;
      cbn [read_operand]; destruct (accessible _ _ _); [discriminate|reflexivity]).
  assert (Typed : audit_decode last_read = Some (Ordinary (ILoad S64 (mkAddress RAX 0) R10)))
    by reflexivity.
  rewrite (audit_decode_sound rt h _ _ _ Typed),audit_incoming.
  unfold read_argument, effective_address. cbn [address_base address_displacement].
  rewrite Z.add_0_r, wrap_small by apply get_reg_range.
  destruct (accessible _ _ _); [discriminate|reflexivity].
Qed.

Lemma blocked_data fuel rt hs entry code s n pc part :
  first_blocked fuel rt hs entry code s = Some (n,pc) ->
  nth_error code pc = Some (fault_line part) ->
  (exists v, arrives rt hs entry code s n pc v /\
    accessible S64 (fault_address part v) v = false /\
    procedure_step rt (hs n pc) (fault_line part) v = None) /\
  forall budget, run_loop budget rt hs entry code s = None.
Proof.
  intros Search Line.
  destruct (first_blocked_sound _ _ _ _ _ _ _ _ Search)
    as ((v & op & suffix & args & Seen & At & Step) & Never).
  split; [|exact Never]. exists v. split; [exact Seen|].
  rewrite Line in At. injection At as Eq. rewrite <- Eq in Step.
  split; [exact (read_failed _ _ _ _ Step)|exact Step].
Qed.

(** The fuel supply cannot change any of these
    failures into a completed run. The machine
    genuinely reaches the indicated instruction
    and cannot read all eight bytes of its operand. *)

Theorem follow_unmapped hs part :
  let s := follow_machine Boxed false 12288 (missing_byte part) in
  let n := fault_tick part in
  let pc := fault_position part in
  (exists v, arrives follow_runtime hs follow_entry follow_file s n pc v /\
    accessible S64 (fault_address part v) v = false /\
    procedure_step follow_runtime (hs n pc) (fault_line part) v = None) /\
  forall fuel, run_loop fuel follow_runtime hs follow_entry follow_file s = None.
Proof.
  exact (blocked_data 100 follow_runtime hs follow_entry follow_file
    (follow_machine Boxed false 12288 (missing_byte part))
    (fault_tick part) (fault_position part) part (follow_faults hs part)
    (fault_line_at part)).
Qed.
