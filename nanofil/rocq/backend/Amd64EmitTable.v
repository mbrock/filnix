(** An allocated function contains a prologue, a list of blocks
    and a tail with failure handlers and other code. We prove that
    their certificates fit together. A block can jump to an earlier
    block or fall through to the next one.

    Each fragment checks its own rows against the complete code
    and table. In particular a jump must establish the destination's
    facts even when the destination belongs to another fragment. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Word Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt Amd64AuditDecode
  Amd64AuditTable Text Plan Regs Amd64Survives Amd64StaticUsesLines.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Lemma fragment_split {A : Type} code (weak : A -> A -> bool) step table pc xs ys :
  check_rows code weak step table pc (xs ++ ys) =
    (check_rows code weak step table pc xs &&
     check_rows code weak step table (pc + List.length xs) ys).
Proof.
  revert pc. induction xs as [|[x|] xs IH]; intros pc; cbn [app List.length check_rows].
  - now rewrite Nat.add_0_r.
  - rewrite Nat.add_succ_r. destruct (certified_line _ _ _ _ _ _); [apply IH|reflexivity].
  - rewrite Nat.add_succ_r. apply IH.
Qed.

(** ## Certificates for a list of blocks

    We give the producer the current line number and the remaining
    blocks. The emitter uses the next block to decide whether it
    can leave out a jump. We advance the line number by the size of
    the emitted block, independently of the proposed certificate. *)

Section Blocks.
Context {A : Type} (rc : rctx) (code : list line) (table : list (option A))
  (weak : A -> A -> bool) (step : nat -> A -> opcode -> option A)
  (emit_rows : nat -> eblock -> list eblock -> list (option A)).

Fixpoint body_rows pc blocks :=
  match blocks with
  | [] => []
  | b :: rest =>
      emit_rows pc b rest ++ body_rows (pc + List.length (emitted_block rc b rest)) rest
  end.

Fixpoint local_checks pc blocks : Prop :=
  match blocks with
  | [] => True
  | b :: rest =>
      let width := List.length (emitted_block rc b rest) in
      List.length (emit_rows pc b rest) = width /\
      check_rows code weak step table pc (emit_rows pc b rest) = true /\
      local_checks (pc + width) rest
  end.

Theorem body_checked pc blocks :
  local_checks pc blocks ->
  List.length (body_rows pc blocks) = List.length (reblocks_lines_acc rc blocks []) /\
  check_rows code weak step table pc (body_rows pc blocks) = true.
Proof.
  assert (Len : forall bs acc, List.length (reblocks_lines_acc rc bs acc) =
      List.length acc + List.length (reblocks_lines_acc rc bs [])).
  { induction bs as [|b rest IH]; intro acc.
    - cbn [reblocks_lines_acc]. unfold rev'. rewrite <- !rev_alt, !length_rev. cbn. lia.
    - cbn [reblocks_lines_acc]. rewrite (IH (rev_append _ acc)), (IH (rev_append _ [])).
      rewrite !rev_append_rev, !length_app. cbn. lia. }
  revert pc. induction blocks as [|b rest IH]; intros pc Local; [now split|].
  cbn [local_checks] in Local. destruct Local as (Width & Valid & Next).
  destruct (IH _ Next) as [Size Checked].
  cbn [body_rows]. rewrite fragment_split, length_app, Width, Valid, Checked, Size.
  split; [|reflexivity].
  change (List.length (emitted_block rc b rest) +
    List.length (reblocks_lines_acc rc rest []) =
    List.length (reblocks_lines_acc rc rest (rev_append (emitted_block rc b rest) []))).
  rewrite (Len rest (rev_append _ [])), rev_append_rev, length_app, length_rev. cbn. lia.
Qed.
End Blocks.

(** ## The complete function

    The ordinary emitter chooses the allocation and the frame.
    We recover that exact context and use it in the producer.
    This theorem leaves the local checks to proofs about the
    instructions that the producer handles. *)

Theorem allocated_table {A : Type} sy f pl code entry (start : A) weak step :
  function_code_allocated sy f pl = Some code ->
  exists rc tail,
    allocated_context sy f pl = Some rc /\
    code = allocated_head f pl rc ++ reblocks_lines_acc rc (allocated_blocks pl) [] ++ tail /\
    forall header footer emit_rows,
    let base := List.length (allocated_head f pl rc) in
    let blocks := allocated_blocks pl in
    let body := body_rows rc emit_rows base blocks in
    let table := header ++ body ++ footer in
    List.length header = base ->
    List.length footer = List.length tail ->
    checked_edge weak table start (label_pc code entry) = true ->
    check_rows code weak step table 0 header = true ->
    local_checks rc code table weak step emit_rows base blocks ->
    check_rows code weak step table (base + List.length body) footer = true ->
    check_control code entry start weak step table = true.
Proof.
  intro Compiled.
  destruct (allocated_body_at _ _ _ _ Compiled) as (rc & tail & Context & _ & Layout).
  exists rc,tail. split; [exact Context|]. split; [exact Layout|].
  intros header footer emit_rows base blocks body table Head Tail Entry Prologue Local Epilogue.
  destruct (body_checked _ _ _ _ _ _ _ _ Local) as [Size Checked].
  fold body in Checked,Size. fold blocks in Layout.
  unfold check_control. rewrite Entry, !andb_true_iff. split; [split; [|reflexivity]|].
  - apply Nat.eqb_eq. unfold table. rewrite Layout, !length_app, Head, Tail, Size. reflexivity.
  - change (check_rows code weak step table 0 (header ++ body ++ footer) = true).
    now rewrite !fragment_split, Prologue, Head, Nat.add_0_l, Checked, Epilogue.
Qed.
