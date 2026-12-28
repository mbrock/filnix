(** The loop may read the word only after the
    initial store. A read-only pointer could pass
    the later read checks in isolation. We prove that
    it cannot reach them through this procedure.

    We need no assumption about the memory map for
    the payload. Even a machine that would fault at
    the store must first reach it. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64LoopTrace Amd64LoopAttempt Amd64AuditWorld Amd64AuditCheck Amd64AuditDecode
  Amd64AuditControl Amd64CursorLoop Amd64CursorLoopLocations Amd64CursorLoopAccess.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## A fact on control edges

    The table records a single bit. We set it at the
    store and keep it through the loop and the normal
    return. We check that no edge into the loop skips
    that store. *)

Definition after_store pc := (40 <=? pc) && (pc <=? 79).
Definition store_step pc pre (_ : opcode) := Some (pre || (pc =? 39)).
Definition store_weaker (a b : bool) := negb b || a.
Definition store_table :=
  map (fun pc => match nth_error repeat_byte_table pc with
    | Some (Some _) => Some (after_store pc)
    | _ => None
    end) (seq 0 (List.length repeat_byte_code)).

Lemma store_certificate :
  check_control repeat_byte_code repeat_byte_entry false store_weaker store_step store_table = true.
Proof. vm_compute. reflexivity. Qed.

Lemma store_mark pc bit :
  nth_error store_table pc = Some (Some bit) -> bit = after_store pc.
Proof.
  unfold store_table. rewrite nth_error_map. intro At.
  assert (Range : pc < List.length repeat_byte_code).
  { rewrite <- (length_seq (List.length repeat_byte_code) 0).
    apply nth_error_Some. intro Bad. rewrite Bad in At. discriminate. }
  rewrite nth_error_seq, (proj2 (Nat.ltb_lt _ _) Range) in At.
  cbn [option_map Nat.add] in At.
  destruct (nth_error repeat_byte_table pc) as [[pre|]|]; try discriminate.
  now injection At.
Qed.

Definition store_granted w bit (_ : machine) :=
  bit = true -> loop_access w Write = Some ok.

Theorem loop_needs_write w rt hs tick pc v :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  loop_arrival w rt hs tick pc v -> 39 <= pc <= 79 ->
  loop_access w Write = Some ok.
Proof.
  intros Layout Poll Seen Range.
  assert (Store : forall k u, loop_arrival w rt hs k 39 u -> loop_access w Write = Some ok).
  { intros k u At. exact (repeat_byte_grant _ _ _ _ _ _ Write Layout Poll At
      (or_introl (conj eq_refl eq_refl))). }
  destruct (Nat.eq_dec pc 39) as [->|Other]; [exact (Store _ _ Seen)|].
  assert (Transfer : transfer_preserves rt hs repeat_byte_entry repeat_byte_code (initial w)
      store_step (store_granted w)).
  { intros n i s pre l op post dst t Prior _ _ Before Step _.
    injection Step as <-. unfold store_granted. rewrite orb_true_iff, Nat.eqb_eq.
    intros [Old| ->]; [exact (Before Old)|exact (Store _ _ Prior)]. }
  assert (Weak : forall a b s, store_granted w a s -> store_weaker a b = true ->
      store_granted w b s).
  { intros [] [] s Valid Eq; try discriminate; try exact Valid. }
  destruct (control_sound rt hs _ _ (initial w) _ _ _ _ (store_granted w)
    store_certificate ltac:(intros Bad; discriminate) Weak Transfer _ _ _ Seen)
    as (bit & Row & Granted & _).
  apply Granted. rewrite (store_mark _ _ Row). unfold after_store.
  rewrite andb_true_iff, !Nat.leb_le. lia.
Qed.

(** ## Denial on a partial run

    A rejected write excludes the initial store, both
    loads and the normal return. The claim covers all
    arrivals, including an instruction that has yet to
    execute. The trace version counts only successful
    instructions. *)

Corollary loop_denied_attempt w rt hs reason :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  loop_access w Write = Some (RTrap reason) ->
  forall tick pc v, loop_arrival w rt hs tick pc v -> pc < 39 \/ 79 < pc.
Proof.
  intros Layout Poll Denied tick pc v Seen.
  destruct (lt_dec pc 39) as [|Lo]; [lia|]. destruct (lt_dec 79 pc) as [|Hi]; [lia|].
  pose proof (loop_needs_write _ _ _ _ _ _ Layout Poll Seen ltac:(lia)). congruence.
Qed.

Theorem loop_denied_trace w rt hs reason trace :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  loop_access w Write = Some (RTrap reason) ->
  loop_trace rt hs repeat_byte_entry repeat_byte_code (initial w) trace ->
  forall pc, 39 <= pc <= 79 -> count_occ Z.eq_dec (map fst trace) (Z.of_nat pc) = 0.
Proof.
  intros Layout Poll Denied Path pc Inside.
  apply count_occ_not_In. intro Member. apply In_nth_error in Member as (tick & At).
  rewrite nth_error_map in At. destruct (nth_error trace tick) as [[p out]|] eqn:Here;
    [|discriminate].
  injection At as ->. pose proof (visit_arrives _ _ _ _ _ _ _ _ _ Path Here) as Seen.
  destruct (loop_denied_attempt _ _ _ _ Layout Poll Denied _ _ _ Seen); lia.
Qed.
