(** We ask a question that a [[check|bounds check]]
    cannot answer. When a function writes a word and reads
    one byte back, does the native load select the byte
    named in the IR?

    The safety table already tells us which input each
    address comes from. A second table says how far the
    machine has got through the store and the load. We
    relate each of its rows to the real machine state. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Procedure Amd64LoopAttempt Amd64AuditWorld Amd64AuditState Amd64AuditFacts
  Amd64AuditClaims Amd64AuditDecode Amd64AuditRegisters Amd64AuditEffect
  Amd64AuditPermit Amd64AuditAccess Amd64AuditCheck Amd64Location.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The question and the evidence

    The question names the register that carries the pointer
    on entry, the requested byte and the position of the
    literal in the assembly. The checker reads the literal
    from that instruction. A caller can compare the decoded
    word with the source constant. *)

Record readback := Readback {
  rb_input : gpr;
  rb_offset : Z;
  rb_literal : nat
}.

Definition rb_base q w := get_reg S64 (rb_input q) (initial w).
Definition rb_byte q value := byte_of value (rb_offset q).

Definition encoded_word op :=
  match op with
  | Immediate S64 i _ => Some (wrap S64 (signed_at S32 i))
  | Ordinary (IMov S64 (SImm i) _) => Some (wrap S64 i)
  | _ => None
  end.

Definition readback_word q code :=
  match nth_error code (rb_literal q) with
  | Some l =>
      match audit_decode l with
      | Some op => encoded_word op
      | None => None
      end
  | None => None
  end.

Lemma encoded_here q code l op value :
  readback_word q code = Some value ->
  nth_error code (rb_literal q) = Some l -> audit_decode l = Some op ->
  encoded_word op = Some value.
Proof.
  unfold readback_word. intros Word Here Decode.
  now rewrite Here, Decode in Word.
Qed.

Definition rb_target q table pc addr d :=
  match nth_error table pc with
  | Some (Some k) =>
      has_origin (Origin (rb_input q) d) (address_origin (words k) addr)
  | _ => false
  end.

Lemma rb_target_sound a code entry q table pc addr d w rt hs n v :
  location_table a code entry table ->
  well_placed a w -> poll_contract a w rt ->
  arrives rt hs entry code (initial w) n pc v ->
  rb_target q table pc addr d = true ->
  effective_address addr v = wrap S64 (rb_base q w + d).
Proof.
  intros Rows Layout Poll Seen.
  destruct (Rows w rt hs Layout Poll n pc v Seen) as (k & At & _ & Known & _).
  unfold rb_target. rewrite At. intro Found. apply has_origin_eq in Found.
  exact (address_origin_sound _ _ _ _ _ Known Found).
Qed.

(** ## Progress through the two operations

    A wide literal may spend one instruction in a register.
    After the store, we remember all eight bytes. The
    selected byte may stay in a register or move to a
    frame slot before the return. The final row records
    both the result and the normal return status. *)

Inductive phase :=
| Waiting
| Prepared (r : gpr)
| Written
| Selected (r : gpr)
| Returning
| Spilled (offset : Z).

Definition phase_eqb x y :=
  match x, y with
  | Waiting, Waiting | Written, Written | Returning, Returning => true
  | Spilled d, Spilled e => d =? e
  | Prepared r, Prepared s | Selected r, Selected s => gpr_eqb r s
  | _, _ => false
  end.

Lemma phase_eqb_eq x y : phase_eqb x y = true <-> x = y.
Proof.
  destruct x,y; cbn [phase_eqb]; rewrite ?gpr_eqb_eq, ?Z.eqb_eq; split; congruence.
Qed.

Record word_written a q w value v : Prop := {
  word_fits : rb_base q w + 8 <= size_modulus S64;
  word_granted : admitted_payload a w (rb_base q w) 8 Write 1;
  word_bytes : forall i, 0 <= i < 8 ->
    bytes v (rb_base q w + i) = byte_of value i
}.

Definition readback_result a q w value v :=
  word_written a q w value v /\
  get_reg S32 RDX v = rb_byte q value /\
  get_reg S8 RAX v = 0.

Definition phase_holds a q w value stage v :=
  match stage with
  | Waiting => True
  | Prepared r => get_reg S64 r v = value
  | Written => word_written a q w value v
  | Selected r => word_written a q w value v /\ get_reg S32 r v = rb_byte q value
  | Spilled d => word_written a q w value v /\
      read_at S32 (bytes v) (effective_address (mkAddress RBP d) v) = rb_byte q value
  | Returning => readback_result a q w value v
  end.

Lemma phase_weaker a q w value x y v :
  phase_holds a q w value x v -> phase_eqb x y = true -> phase_holds a q w value y v.
Proof. intros Known Eq. now apply phase_eqb_eq in Eq as ->. Qed.

Lemma word_unchanged a q w value v t :
  word_written a q w value v -> bytes t = bytes v -> word_written a q w value t.
Proof.
  intros [Fits Grant WrittenBytes] Same. constructor; [exact Fits|exact Grant|].
  now rewrite Same.
Qed.

(** ## Reading the selected byte

    In the machine model a register addition can wrap.
    After the store, the permission for all eight bytes
    rules out wraparound for every requested offset. *)

Lemma rb_byte_range q value : 0 <= rb_byte q value < 256.
Proof. unfold rb_byte, byte_of. apply Z.mod_pos_bound. lia. Qed.

Lemma rb_index_exact a q w value v :
  0 <= rb_offset q < 8 -> word_written a q w value v ->
  wrap S64 (rb_base q w + rb_offset q) = rb_base q w + rb_offset q.
Proof.
  intros Range [Fits _ _]. apply wrap_small.
  assert (0 <= rb_base q w) by apply get_reg_range. lia.
Qed.

Lemma rb_read_written a q w value v :
  0 <= rb_offset q < 8 -> word_written a q w value v ->
  read_at S8 (bytes v) (rb_base q w + rb_offset q) = rb_byte q value.
Proof.
  intros Range [_ _ Stored]. cbn [read_at size_bytes read_bytes].
  rewrite (Stored _ Range), Z.mul_0_r, Z.add_0_r. apply Z.mod_small.
  apply (rb_byte_range q value).
Qed.

Lemma rb_store_bytes a q w v value :
  rb_base q w + 8 <= size_modulus S64 ->
  admitted_payload a w (rb_base q w) 8 Write 1 ->
  word_written a q w (wrap S64 value)
    (set_bytes (write_at S64 (bytes v) (rb_base q w) value) v).
Proof.
  intros Fits Permit. constructor; [exact Fits|exact Permit|].
  intros i Range. cbn [set_bytes bytes]. rewrite <- write_at_wrap.
  exact (write_bytes_inside 8 (bytes v) (rb_base q w) (wrap S64 value) i Range).
Qed.
