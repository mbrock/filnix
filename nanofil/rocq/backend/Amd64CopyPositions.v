(** The word moves have variable length. They
    introduce no labels, so we can locate every
    branch target after them by adding the length
    of the moves to its position in the suffix. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Labels Amd64LoopAttempt Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditCheck Amd64AuditTable Amd64AuditABIRun Amd64AuditDecodedRange Amd64LocationEntry
  Amd64EmitLinear Amd64EmitPair Amd64EmitLinks Amd64LoopGuard Amd64EmitPrepared Amd64EmitWalkABI
  Amd64PatchBody Amd64PatchCode Amd64BufferGuard
  Amd64WordMoves Amd64CopyLoop Amd64CopyEvidence Amd64CopyBody Amd64CopyCode Amd64CopyEntry
  Amd64CopyBackedge Amd64CopyGuard Amd64CopyGraph.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition copy_before n :=
  copy_header ++ [label (block_label copy_cx (TAtom "entry"));
                  label (block_label copy_cx (TAtom "loop"))] ++
    copy_setup ++ copy_guard n.

Definition copy_suffix n :=
  copy_back ++ [label (block_label copy_cx (TAtom "exit"))] ++
    copy_exit ++ copy_exception ++ copy_handler n ++ copy_info n.

Definition turn_pc ms := 37 + List.length (flat_map copy_lines ms).

Lemma copy_parts n ms :
  copy_listing n ms = copy_before n ++ flat_map copy_lines ms ++ copy_suffix n.
Proof.
  unfold copy_listing, copy_body, copy_before, copy_suffix, copy_guard.
  now rewrite <- !app_assoc.
Qed.

Lemma copy_plain ms : symbolic_labels (flat_map copy_lines ms) = [].
Proof. induction ms as [|[[] z] ms IH]; [reflexivity|exact IH|exact IH]. Qed.

Theorem copy_unique n ms : unique_labels (copy_listing n ms) = true.
Proof.
  apply unique_labels_spec. rewrite copy_parts, !symbolic_labels_app, copy_plain.
  match goal with
  | |- NoDup ?xs => exact (NoDup_nodup string_dec xs)
  end.
Qed.

Lemma copy_at_front n ms :
  label_pc (copy_listing n ms) copy_entry = Some 5 /\
  label_pc (copy_listing n ms) copy_loop_target = Some 24.
Proof. now split. Qed.

Lemma moves_at n ms :
  placed (copy_listing n ms) 37 (flat_map copy_lines ms).
Proof.
  rewrite copy_parts. change 37 with (List.length (copy_before n)). apply placed_slice.
Qed.

Lemma skip_to_suffix n ms :
  skipn (turn_pc ms) (copy_listing n ms) = copy_suffix n.
Proof.
  rewrite copy_parts. unfold turn_pc. change 37 with (List.length (copy_before n)).
  rewrite <- length_app, app_assoc, skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.

Lemma pc_beyond target pre post j :
  skips_label target pre = true -> label_pc post target = Some j ->
  label_pc (pre ++ post) target = Some (List.length pre + j).
Proof.
  induction pre as [|l pre IH]; [auto|].
  cbn [skips_label forallb app label_pc List.length].
  rewrite andb_true_iff. intros [Miss Tail] Here.
  destruct (seek target l); [|discriminate]. now rewrite (IH Tail Here).
Qed.

Lemma copy_beyond n ms target j :
  skips_label target (copy_before n) = true ->
  label_pc (copy_suffix n) target = Some j ->
  label_pc (copy_listing n ms) target = Some (turn_pc ms + j).
Proof.
  intros Clear Here. rewrite copy_parts, app_assoc.
  unfold turn_pc. change 37 with (List.length (copy_before n)). rewrite <- length_app.
  apply pc_beyond; [|exact Here].
  rewrite skips_app, Clear. now apply no_labels_skip, copy_plain.
Qed.

Lemma copy_targets n ms :
  let pc := turn_pc ms in
  label_pc (copy_listing n ms) copy_poll_target = Some (pc + 12) /\
  label_pc (copy_listing n ms) copy_exit_target = Some (pc + 14) /\
  label_pc (copy_listing n ms) (copy_failure n) = Some (pc + 32).
Proof.
  intro pc. repeat split; apply copy_beyond; try reflexivity.
  unfold copy_suffix. rewrite copy_handler_parts.
  rewrite !app_assoc, <- app_assoc.
  match goal with
  | |- label_pc (?pre ++ _) _ = _ => change 32 with (S (List.length pre))
  end.
  apply first_label. reflexivity.
Qed.

Lemma decoded_suffix n ms pc ops :
  decoded_range (copy_suffix n) pc ops ->
  decoded_at (copy_listing n ms) (turn_pc ms + pc) ops.
Proof.
  intro Decode. apply decoded_range_at. unfold decoded_range.
  rewrite Nat.add_comm, <- skipn_skipn, skip_to_suffix. exact Decode.
Qed.

Lemma line_suffix n ms pc :
  nth_error (copy_listing n ms) (turn_pc ms + pc) = nth_error (copy_suffix n) pc.
Proof. now rewrite <- nth_error_skipn, skip_to_suffix. Qed.

(** ## The row at the check

    The machine can reach this row from the prologue
    or from another trip. The same row describes the
    pointer after either path. *)

Definition copy_proof n ms :=
  graph_table frag_rows copy_prefix (copy_graph n ms) (copy_info n).

Record checked_copy n ms w rt : Prop := {
  checked_span : (0 < n < 2 ^ 31)%Z;
  checked_layout : well_placed copy_bounds w;
  checked_frame : frame_ready 88 w;
  checked_poll : poll_contract copy_bounds w rt;
  checked_listing :
    abi_table copy_bounds (copy_listing n ms) copy_entry copy_cx (copy_proof n ms) = true
}.

Theorem prepare_copy n s d ms w rt :
  valid (loop_module n s d ms) = Some true -> (n <= 2147483647)%Z ->
  well_placed copy_bounds w -> frame_ready 88 w -> poll_contract copy_bounds w rt ->
  checked_copy n (moves s d ms) w rt.
Proof.
  intros Valid Size Layout Frame Poll.
  constructor; try assumption.
  - pose proof (proj1 (copy_bounded _ _ _ _ Valid)). lia.
  - exact (loop_table_checked _ _ _ _ Valid Size).
Qed.

Lemma copy_prepared n ms w rt :
  checked_copy n ms w rt ->
  prepared_call copy_bounds (copy_listing n ms) copy_entry w rt.
Proof.
  intros [_ Layout Ready Poll Table].
  constructor; try assumption. now exists copy_cx,(copy_proof n ms).
Qed.

Lemma copy_ready_row n ms : nth_error (copy_proof n ms) 26 = Some (Some copy_ready).
Proof. reflexivity. Qed.

Theorem copy_known n ms w rt hs tick u :
  checked_copy n ms w rt ->
  arrives rt hs copy_entry (copy_listing n ms) (initial w) tick 26 u ->
  holds_all copy_bounds w copy_ready u.
Proof.
  intros [_ Layout Ready Poll Checked] Seen.
  exact (known_at _ _ _ _ _ _ _ _ _ _ _ _ Checked Layout Poll Seen (copy_ready_row n ms)).
Qed.
