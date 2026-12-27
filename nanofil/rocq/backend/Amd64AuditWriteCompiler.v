(** We check one pointer-writing procedure in isolation
    and carry the result over to the whole assembly file.
    This includes the positions of the marking-symbol
    load and the two adjacent transfer instructions. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Checks Compile Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt Amd64Poll Amd64Barrier Amd64Ensure
  Amd64AuditLines Amd64AuditWorld Amd64AuditCheck Amd64AuditInterface
  Amd64AuditPiece Amd64AuditSelected Amd64AuditWritePermission Amd64AuditWriteRun.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Positions in a larger file

    A marking test needs its preceding symbol load.
    A shadow store needs its following primary store.
    Each neighbor shifts by the length of the prefix
    that the compiler put before the procedure. *)

Lemma prefix_before_file before code after off body :
  instructions_before code off body = true ->
  instructions_before (before ++ code ++ after) (List.length before + off) body = true.
Proof.
  rewrite !instructions_before_spec. intros (start & -> & Placed).
  exists (List.length before + start). split; [lia|].
  intros j l At. rewrite <- Nat.add_assoc, piece_line.
  - exact (Placed _ _ At).
  - apply nth_error_Some. now rewrite (Placed _ _ At).
Qed.

Lemma paired_in_file before code after off :
  paired_store code off ->
  paired_store (before ++ code ++ after) (List.length before + off).
Proof.
  unfold paired_store. intro Pair. rewrite <- Nat.add_succ_r, piece_line.
  - exact Pair.
  - apply nth_error_Some. now rewrite Pair.
Qed.

Lemma write_in_file before code after off h l v a w storage rt :
  write_attempt a w storage rt code off h l v ->
  write_attempt a w storage rt (before ++ code ++ after) (List.length before + off) h l v.
Proof.
  intros (op & stack & Typed & Permit & Indexed & Step).
  exists op,stack. split; [exact Typed|]. split.
  - destruct Permit as [Basic|[-> Extra]]; [now left|right].
    split; [reflexivity|]. destruct Extra as [Barrier|[[-> [Load Mark]]|[-> [Pair Rest]]]].
    + now left.
    + right. left. split; [reflexivity|]. split; [now apply prefix_before_file|exact Mark].
    + right. right. split; [reflexivity|]. split; [now apply paired_in_file|exact Rest].
  - split; [|exact Step]. intros addr index Mode.
    destruct (Indexed _ _ Mode) as (Store & Base & Reg & Pair & Shadow).
    exact (conj Store (conj Base (conj Reg (conj (paired_in_file _ _ _ _ Pair) Shadow)))).
Qed.

(** ## From the compiler interface to all visits

    The compiler supplies the entry symbol, context
    and stack bounds. The control proof confines every
    visit in the file to this procedure's own code. *)

Definition write_helpers := [poll_helper;ensure_helper;barrier_helper].

Definition write_entry rounds p :=
  let spec := entry_spec p in
  write_audit rounds (bounds spec) (entry_code p) (symbol spec) (context spec).

Lemma write_control_sound rounds outputs item p :
  selected_control_for write_helpers outputs item p ->
  write_entry rounds p = true ->
  let a := bounds (entry_spec p) in
  let entry := symbol (entry_spec p) in
  write_safe a (entry_code p) entry /\ write_safe a (entry_file p) entry.
Proof.
  intros (Whole & _ & _ & Confined & _) Checked.
  pose proof (write_audit_safe _ _ _ _ _ Checked) as Local.
  split; [exact Local|].
  intros w storage rt hs Layout Metadata Runtime n pc v Seen.
  rewrite Whole in Seen |- *.
  destruct (Confined _ _ _ _ _ _ Seen) as (off & -> & Inside & Here).
  destruct (Local _ _ _ _ Layout Metadata Runtime _ _ _ Here) as [Safe At].
  split; [exact Safe|]. intros name suffix args Line. rewrite piece_line in Line by exact Inside.
  apply write_in_file. exact (At _ _ _ Line).
Qed.
