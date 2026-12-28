(** We combine the rows for a block's label, instructions
    and jump. The last part depends on which block comes
    next. The emitter can omit a jump when the machine
    would fall through to its destination.

    We start with blocks of word loads and stores. The
    proof of a jump can use the complete table, so its
    destination can precede the current block. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout Emit Regs Amd64Machine Amd64Flow
  Amd64ProcedureLoop Amd64AuditDecode Amd64AuditClaims Amd64AuditTable
  Amd64AuditABIRun Amd64AuditInterface Amd64AuditSafety
  Amd64Survives Amd64StaticUsesLines Amd64EmitTable Amd64EmitLinear
  Amd64EmitStable Amd64EmitWords.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition block_instructions rc eb :=
  reinsts_lines_acc rc (eb_label eb) (eb_insts eb) [].
Definition block_exit rc eb rest :=
  let next := match rest with b :: _ => Some (eb_label b) | [] => None end in
  rejump_lines rc (eb_label eb) next (eb_jump eb).

Definition certifies_at a code cx table pc (lines : list line) rows :=
  List.length rows = List.length lines /\
  check_rows code weaker (abi_transfer a code cx) table pc rows = true.

Definition checks_exit a code cx table pc k lines rows :=
  checked_edge weaker table k (Some pc) = true /\
  certifies_at a code cx table pc lines rows.

Definition word_block a code cx rc pc k eb exit_rows :=
  option_map (fun rows => Some k :: rows ++ exit_rows)
    (certify_words a code cx rc (S pc) k (eb_insts eb)).

(** ## The label and body

    The incoming facts must hold on the first instruction.
    If the block has no instructions, the jump receives
    those facts directly. *)

Theorem word_block_checked a code cx rc pc k eb rest exit_rows :
  Forall (supported_word rc k) (eb_insts eb) ->
  exists rows, word_block a code cx rc pc k eb exit_rows = Some rows /\
    forall table,
      placed code pc (emitted_block rc eb rest) ->
      placed table pc rows ->
      checks_exit a code cx table (S pc + List.length (block_instructions rc eb)) k
        (block_exit rc eb rest) exit_rows ->
      checks_exit a code cx table pc k (emitted_block rc eb rest) rows.
Proof.
  intro Supported.
  destruct (emitted_words a code cx rc (eb_label eb) (S pc) k _ Supported)
    as (body & Made & Width & Checked).
  exists (Some k :: body ++ exit_rows). split.
  - unfold word_block. now rewrite Made.
  - intros table [Label Body] [Slot Rows] [Edge [ExitSize Exit]].
    apply placed_append in Body as [Here _]. apply placed_append in Rows as [Inside _].
    destruct (Checked table Here Inside Edge) as [First Passed].
    split.
    + cbn [checked_edge]. now rewrite Slot, self_edge.
    + split.
      * unfold emitted_block. cbn [List.length]. now rewrite !length_app, Width, ExitSize.
      * cbn [check_rows]. unfold certified_line. rewrite Label.
        cbn [label line_transfer forallb next_pc resume_pc]. rewrite First.
        rewrite fragment_split, Passed, Width. exact Exit.
Qed.

(** ## A direct edge

    When there are no moves to perform, the emitter can use
    a single jump or no instruction at all. In either case
    we ask only that the destination accepts the invariant. *)

Definition goto_rows (k : knowledge) (fall : bool) := if fall then [] else [Some k].

Lemma jump_keeps a code cx pc k target :
  exists post,
    abi_transfer a code cx pc k (Jump None target) = Some post /\
    weaker post k = true.
Proof.
  exists (Amd64AuditSpans.learn a code pc cx k). split.
  - destruct (Amd64AuditSpans.learn a code pc cx k) eqn:Learn.
    unfold abi_transfer, Amd64AuditABI.with_saves, Amd64AuditRun.audit_transfer.
    now rewrite Learn.
  - destruct (Amd64EmitReuse.learning_preserves a code pc cx k) as [Same Keep].
    apply knowledge_order. split; [rewrite Same|exact Keep]. split; auto.
Qed.

Definition edge_pc code pc rc t next :=
  if to_next t next then Some pc
  else label_pc code (block_label (rc_cx rc) (edge_label t)).

Theorem goto_checked a code cx table rc b next t pc k :
  redge_moves rc b t "j" = [] ->
  placed code pc (rejump_lines rc b next (EJumpPlain (PJump (JGoto t)))) ->
  placed table pc (goto_rows k (to_next t next)) ->
  checked_edge weaker table k (edge_pc code pc rc t next) = true ->
  checks_exit a code cx table pc k (rejump_lines rc b next (EJumpPlain (PJump (JGoto t))))
    (goto_rows k (to_next t next)).
Proof.
  intro Plain. cbn [rejump_lines rpjump_lines].
  unfold rselected_edge, redge, edge_pc. rewrite Plain.
  destruct (to_next t next).
  - intros _ _ Edge. exact (conj Edge (conj eq_refl eq_refl)).
  - intros [Line _] [Row _] Edge. split.
    + cbn [checked_edge]. now rewrite Row,self_edge.
    + split; [reflexivity|].
      set (target := block_label (rc_cx rc) (edge_label t)).
      destruct (jump_keeps a code cx pc k target) as (post & Transfer & Weak).
      pose proof (stronger_edge _ _ _ _ Weak Edge) as Good.
      cbn [goto_rows check_rows]. unfold certified_line. rewrite Line.
      change ((if match abi_transfer a code cx pc k (Jump None target) with
        | Some k' => checked_edge weaker table k' (label_pc code target) && true
        | None => false end then true else false) = true).
      fold target in Good. now rewrite Transfer, Good.
Qed.

(** ## The allocated block

    We need the allocator's home for each operand and the
    facts at one destination. The producer makes a row for
    each emitted line, including a jump only when the emitter
    retains it. *)

Definition following (rest : list eblock) :=
  match rest with b :: _ => Some (eb_label b) | [] => None end.

Definition goto_block a code cx rc pc k eb rest t :=
  word_block a code cx rc pc k eb (goto_rows k (to_next t (following rest))).

Theorem certify_goto_block a code cx rc pc k eb rest t :
  eb_jump eb = EJumpPlain (PJump (JGoto t)) ->
  redge_moves rc (eb_label eb) t "j" = [] ->
  Forall (supported_word rc k) (eb_insts eb) ->
  exists rows, goto_block a code cx rc pc k eb rest t = Some rows /\
    forall table,
      placed code pc (emitted_block rc eb rest) ->
      placed table pc rows ->
      checked_edge weaker table k
        (edge_pc code (S pc + List.length (block_instructions rc eb)) rc t (following rest)) = true ->
      checks_exit a code cx table pc k (emitted_block rc eb rest) rows.
Proof.
  intros Jump Plain Supported.
  set (next := following rest).
  destruct (word_block_checked a code cx rc pc k eb rest
      (goto_rows k (to_next t next)) Supported) as (rows & Produced & Block).
  exists rows. split; [exact Produced|].
  intros table Here Slots Edge. apply Block; [exact Here|exact Slots|].
  unfold goto_block, word_block in Produced.
  destruct (emitted_words a code cx rc (eb_label eb) (S pc) k _ Supported)
    as (body & Made & Width & _).
  rewrite Made in Produced. injection Produced as <-.
  destruct Here as [_ Here]. destruct Slots as [_ Slots].
  apply placed_append in Here as [_ Exit]. apply placed_append in Slots as [_ Last].
  rewrite Width in Last.
  unfold block_exit. fold next. rewrite Jump in Exit |- *.
  exact (goto_checked a code cx table rc (eb_label eb) next t _ k Plain Exit Last Edge).
Qed.
