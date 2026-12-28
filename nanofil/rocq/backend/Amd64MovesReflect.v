(** What can a successful audit tell us about the addresses
    in the listing? We let the machine instructions use
    different displacements from the ones on the proposed
    rows. Acceptance forces them to agree. It also forces
    every operand to fit the original span.

    The proof looks at two consecutive lines. The first
    must put the promised address in RAX. The second must
    justify reading or writing a full word at that address. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain
  Amd64Checks Amd64Guarded Amd64LoopGuard Amd64AuditGuard Amd64AuditFindGuard
  Amd64AuditOperand Amd64EmitSpan Amd64EmitBounds
  Amd64EmitEnd Amd64Patch Amd64PatchBody Amd64PatchCode Amd64ByteFamily Amd64PatchEntry Amd64EmitLiteral Amd64PatchStore
  Amd64EmitPair Amd64EmitWords Amd64EmitWordStep Amd64EmitWordRun
  Amd64WordMoves Amd64MovesFuse Amd64MovesPlan Amd64MovesBlocks Amd64MovesCode
  Amd64PatchPath Amd64EmitBuffer Amd64MovesSupport Amd64MovesCertificate.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.


Lemma accepted_address code table pc pre n d claimed :
  certified_line code weaker (abi_transfer patch_bounds_abi code patch_cx) table pc pre = true ->
  nth_error code pc = Some (address_line HR10 d) ->
  nth_error table (S pc) = Some (Some (word_middle (between_fields n) HR10 claimed)) ->
  known_reg (words pre) R10 = Some (Origin RDX 0) ->
  d = claimed.
Proof.
  intros Checked Line Row Pointer.
  destruct (certified_instruction _ _ _ _ _ _ _ _ _ Checked Line)
    as (op & post & Decode & Step & Edges).
  assert (Fits : fits_signed S32 d = true).
  { change (option_map (fun addr => Lea addr RAX) (memory_operand (mem d "r10")) =
             Some op) in Decode.
    cbn [mem memory_operand] in Decode.
    destruct (fits_signed S32 d); [reflexivity|discriminate]. }
  change (audit_decode (address_line HR10 d) = Some op) in Decode.
  rewrite (decode_home HR10 _ Fits) in Decode. injection Decode as <-.
  specialize (Edges None (or_introl eq_refl)).
  change (checked_edge weaker table post (Some (S pc)) = true) in Edges.
  unfold checked_edge in Edges. rewrite Row in Edges.
  apply knowledge_order in Edges as [[Regs _] _].
  specialize (Regs RAX (Origin RDX claimed) eq_refl).
  change (Some (word_middle (learn patch_bounds_abi code pc patch_cx pre) HR10 d) =
          Some post) in Step.
  injection Step as <-.
  change (offset_origin (known_reg (words (learn patch_bounds_abi code pc patch_cx pre)) R10) d =
          Some (Origin RDX claimed)) in Regs.
  rewrite (proj1 (learning_preserves _ _ _ _ _)), Pointer in Regs.
  now injection Regs.
Qed.

Lemma no_check_after_lea code pc cx d :
  nth_error code pc = Some (address_line HR10 d) ->
  nonzero_before code (S pc) = false /\ find_guard code (S pc) cx = None.
Proof.
  intro Line. unfold nonzero_before, find_guard, guard_candidates, preceding_target.
  replace (S pc - 1) with pc by lia. rewrite Line. now split.
Qed.

Lemma accepted_data code table pc n m :
  let k := word_middle (between_fields n) HR10 (displacement m) in
  certified_line code weaker (abi_transfer patch_bounds_abi code patch_cx) table (S pc) k = true ->
  nth_error code pc = Some (address_line HR10 (displacement m)) ->
  nth_error code (S pc) = Some (data_line (direction m) HR11) ->
  fits_move n m.
Proof.
  intros k Checked Address Data.
  unfold certified_line in Checked. rewrite Data in Checked.
  destruct (no_check_after_lea _ _ patch_cx _ Address) as [NoNull NoGuard].
  assert (Learn : learn patch_bounds_abi code (S pc) patch_cx k = k).
  { unfold learn. rewrite NoNull, NoGuard. reflexivity. }
  assert (Skip : immediate_permission patch_bounds_abi code (S pc) patch_cx k
                   (data_op (direction m) HR11) = false).
  { unfold immediate_permission, direct_check. rewrite NoGuard.
    now destruct (direction m). }
  assert (Permit : permission patch_bounds_abi k (data_op (direction m) HR11) =
    if move_test n m then Some None else None).
  { unfold move_test. destruct m as [[] d]; cbn [direction displacement] in *.
    all: lazy -[Z.leb Z.add Z.modulo Z.sub orb andb Z.eqb].
    all: rewrite !Z.eqb_refl, !Z.add_0_l, Z.add_0_r; cbn beta iota;
      rewrite !Z.mod_1_r, !orb_false_r, !andb_true_r.
    all: destruct (0 <=? d)%Z, (d + 8 <=? n)%Z; reflexivity. }
  destruct (move_test n m) eqn:Test.
  - unfold move_test in Test. rewrite andb_true_iff, !Z.leb_le in Test. exact Test.
  - assert (Fail : abi_transfer patch_bounds_abi code patch_cx (S pc) k
        (data_op (direction m) HR11) = None).
    { unfold abi_transfer, with_saves, audit_transfer, check_permission.
      rewrite Learn, Permit, Skip. now destruct (direction m). }
    pose proof (decode_data (direction m) HR11) as Decode.
    destruct (direction m); cbn [data_line line_transfer ins] in Decode, Checked.
    all: rewrite Decode, Fail in Checked; discriminate.
Qed.

(** ## All the moves

    The rows for an address calculation and its memory
    operand are consecutive. The proposed displacement
    occurs on the second row, so the first line has to
    establish it before the second can use it. *)

Theorem accepted_offsets code table pc n pre xs ys :
  abi_table patch_bounds_abi code patch_entry patch_cx table = true ->
  known_reg (words pre) R10 = Some (Origin RDX 0) ->
  placed code pc (flat_map move_lines xs) ->
  placed table pc (move_steps n pre ys) ->
  List.length xs = List.length ys ->
  map displacement xs = map displacement ys /\ Forall (fits_move n) xs.
Proof.
  intro Audit. revert pc pre ys.
  induction xs as [|m xs IH]; intros pc pre [|t ys] Pointer Lines Rows Equal;
    try discriminate; [now split; constructor|].
  destruct Lines as (Address & Datum & Tail).
  destruct Rows as (First & Second & More).
  pose proof (certified_at _ _ _ _ _ _ _ _ Audit First) as A.
  pose proof (certified_at _ _ _ _ _ _ _ _ Audit Second) as D.
  pose proof (accepted_address _ _ _ _ _ _ _ A Address Second Pointer) as Eq.
  rewrite <- Eq in D.
  injection Equal as Length.
  destruct (IH (S (S pc)) (between_fields n) ys eq_refl Tail More Length) as [Offsets Good].
  split.
  - cbn [map]. now rewrite Eq, Offsets.
  - constructor; [|exact Good]. exact (accepted_data _ _ _ n m D Address Datum).
Qed.

Lemma move_lines_length ms :
  List.length (flat_map move_lines ms) = 2 * List.length ms.
Proof.
  induction ms as [|m ms IH]; [reflexivity|].
  cbn [flat_map move_lines app List.length]. lia.
Qed.

Lemma move_audit_length n xs ys :
  abi_table patch_bounds_abi (move_listing n xs) patch_entry patch_cx
    (move_table n ys) = true ->
  List.length xs = List.length ys.
Proof.
  unfold abi_table, check_control. rewrite !andb_true_iff. intros [[Length _] _].
  apply Nat.eqb_eq in Length.
  change (List.length (buffer_code n (flat_map move_lines xs)) =
          List.length (buffer_table n (move_steps n after_null ys))) in Length.
  rewrite buffer_pieces in Length.
  unfold buffer_table, pair_rows, buffer_main_rows, buffer_main in Length.
  rewrite !length_app, !blanks_length, steps_size, !move_lines_length in Length.
  change (List.length entry_rows) with (List.length patch_prologue) in Length.
  change (List.length return_rows) with (List.length patch_exit) in Length.
  change (List.length (buffer_checks n)) with (List.length (buffer_guard n)) in Length.
  change (List.length (report_rows n)) with (List.length (report_lines n)) in Length. lia.
Qed.

Definition moves_pc n := buffer_pc + List.length (buffer_guard n).

Lemma move_lines_placed n ms :
  placed (move_listing n ms) (moves_pc n) (flat_map move_lines ms).
Proof.
  unfold move_listing, moves_pc. change buffer_pc with (List.length patch_header).
  pose proof (placed_slice (patch_header ++ buffer_guard n) (flat_map move_lines ms)
    (patch_exit ++ patch_exception ++ patch_handler n ++ patch_info n)) as Lines.
  rewrite length_app, <- app_assoc in Lines. exact Lines.
Qed.

Lemma move_rows_placed n ms :
  placed (move_table n ms) (moves_pc n) (move_steps n after_null ms).
Proof.
  unfold move_table, buffer_table, pair_rows, buffer_main_rows, moves_pc, buffer_pc.
  pose proof (placed_slice (blanks patch_prefix ++ entry_rows ++ buffer_checks n)
    (move_steps n after_null ms)
    (return_rows ++ blanks (patch_gap n) ++ report_rows n ++ blanks (patch_tail n))) as Rows.
  rewrite !length_app, blanks_length, Nat.add_assoc, <- !app_assoc in Rows.
  rewrite <- !app_assoc. exact Rows.
Qed.

Theorem audited_moves n xs ys :
  abi_table patch_bounds_abi (move_listing n xs) patch_entry patch_cx (move_table n ys) = true ->
  map displacement xs = map displacement ys /\ Forall (fits_move n) xs.
Proof.
  intro Audit. exact (accepted_offsets _ _ (moves_pc n) n after_null xs ys Audit eq_refl
    (move_lines_placed _ _) (move_rows_placed _ _) (move_audit_length _ _ _ Audit)).
Qed.

(** ## The exact test

    The rows remember displacements and forget the contents
    of R11. A write permission allows both reads and writes,
    so a change of direction can leave the table intact.
    With the original directions, acceptance is equivalent
    to IR validation and agreement on the displacements. *)

Lemma same_steps n pre xs ys :
  map displacement xs = map displacement ys ->
  move_steps n pre xs = move_steps n pre ys.
Proof.
  revert pre ys. induction xs as [|m xs IH]; intros pre [|t ys] Same;
    [reflexivity|discriminate|discriminate|].
  injection Same as Head Rest.
  cbn [move_steps]. unfold move_rows. now rewrite Head, (IH _ _ Rest).
Qed.

Theorem audited_moves_iff n s d ms proposed :
  (n <= 2147483647)%Z ->
  (abi_table patch_bounds_abi (move_listing n (moves s d ms)) patch_entry patch_cx
    (move_table n proposed) = true <->
   valid (move_module n s d ms) = Some true /\
   map displacement (moves s d ms) = map displacement proposed).
Proof.
  intro Size. split.
  - intro Audit. destruct (audited_moves _ _ _ Audit) as [Offsets Good].
    split; [now apply Amd64MovesValid.moves_valid|exact Offsets].
  - intros [Valid Equal]. unfold move_table.
    rewrite <- (same_steps n after_null _ _ Equal). now apply move_table_checked.
Qed.
