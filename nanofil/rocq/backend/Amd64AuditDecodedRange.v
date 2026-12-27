(** We follow an execution backwards through a run of
    decoded instructions. If the machine reaches the
    line immediately after them, each instruction must
    have completed and fallen through. There is no label
    in the range at which a jump could enter it. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Machine Amd64Procedure Amd64LoopAttempt
  Amd64AuditDecode Amd64AuditDecodeProof.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## A range of instructions

    The decoder checks all the operand widths and
    register names. We can then use the typed operations
    in the proof and evaluate the comparison on the
    compiler's actual output. *)

Definition decoded_range code pc ops :=
  map audit_decode (firstn (List.length ops) (skipn pc code)) = map (@Some opcode) ops.

Definition decoded_at code pc ops :=
  forall i op, nth_error ops i = Some op ->
    exists l, nth_error code (pc+i) = Some l /\ audit_decode l = Some op.

Lemma decoded_range_at code pc ops :
  decoded_range code pc ops -> decoded_at code pc ops.
Proof.
  intros Decoded i op At.
  assert (Bound : i < List.length ops) by (apply nth_error_Some; rewrite At; discriminate).
  unfold decoded_range in Decoded. apply (f_equal (fun xs => nth_error xs i)) in Decoded.
  cbv beta in Decoded. rewrite !nth_error_map, At, nth_error_firstn,
    (proj2 (Nat.ltb_lt _ _) Bound), nth_error_skipn in Decoded.
  destruct (nth_error code (pc+i)) as [l|] eqn:Here; [|discriminate].
  exists l. split; [reflexivity|]. now injection Decoded.
Qed.

Lemma decoded_tail code pc op ops :
  decoded_at code pc (op :: ops) -> decoded_at code (S pc) ops.
Proof.
  intros Decoded i x At.
  rewrite Nat.add_succ_l, <- Nat.add_succ_r.
  exact (Decoded (S i) _ At).
Qed.

(** ## The path to a visit

    The machine may make a different choice of undefined
    flags at each instruction. We retain each step with
    its own choice and the intermediate state it reached. *)

Fixpoint continued rt ops v t : Prop :=
  match ops with
  | [] => t = v
  | op :: rest =>
      exists h u, audit_step rt h op v = Some (Continue None,u) /\ continued rt rest u t
  end.

Theorem decoded_arrival rt hs entry code s pc ops n t :
  decoded_at code pc ops ->
  arrives rt hs entry code s n (pc + List.length ops) t ->
  exists k v, n = k + List.length ops /\ arrives rt hs entry code s k pc v /\
    continued rt ops v t.
Proof.
  revert pc. induction ops as [|op ops IH]; intros pc Decoded Seen.
  - rewrite Nat.add_0_r in Seen. exists n,t. split; [now rewrite Nat.add_0_r|now split].
  - destruct (Decoded 0 op eq_refl) as (l & At & Read). rewrite Nat.add_0_r in At.
    destruct (decoded_instruction _ _ Read) as (name & suffix & args & ->).
    cbn [List.length] in Seen. rewrite Nat.add_succ_r, <- Nat.add_succ_l in Seen.
    destruct (IH _ (decoded_tail _ _ _ _ Decoded) Seen) as (j & u & Count & Prior & Path).
    destruct (arrives_predecessor _ _ _ _ _ _ _ _ _ _ _ Prior At)
      as (k & v & Earlier & Start & Step).
    exists k,v. split; [cbn [List.length]; lia|]. split; [exact Start|].
    exists (hs k pc),u. split; [|exact Path].
    now rewrite (audit_decode_sound rt (hs k pc) _ _ v Read) in Step.
Qed.
