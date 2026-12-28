(** We compose compiler certificates across bounds
    checks. Each check contributes its permission to
    the facts at the next line. The proof covers a
    following label, a data instruction and a second
    check in exactly the same way. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain
  Amd64Checks Amd64Guarded Amd64LoopGuard Amd64AuditGuard Amd64AuditFindGuard
  Amd64AuditOperand Amd64EmitSpan Amd64AuditArrival Amd64EmitBounds Amd64EmitHalf.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.

(** ## Sequences of rows

    The destination of a jump still needs all its
    incoming facts. Inside a sequence the checker can
    use the instruction immediately before the current
    line to justify a new fact. *)

Lemma arrival_split a code cx table pc xs ys :
  arrival_rows a code cx table pc (xs ++ ys) =
    (arrival_rows a code cx table pc xs &&
     arrival_rows a code cx table (pc + List.length xs) ys).
Proof.
  unfold arrival_rows. now rewrite number_rows_append, fragment_split, number_rows_length.
Qed.

Definition arrival_segment a code cx table pc pre lines rows out :=
  List.length rows = List.length lines /\
  (placed code pc lines -> placed table pc rows ->
   joins table (pc + List.length lines) out ->
   checked_edge weaker table pre (Some pc) = true /\
   arrival_rows a code cx table pc rows = true).

Section Composition.
Context (a : call_bounds) (code : list line) (cx : ctx) (table : list (option knowledge)).

Lemma ordinary_segment pc pre ls rows out :
  segment a code cx table pc pre ls rows out ->
  arrival_segment a code cx table pc pre ls rows out.
Proof.
  intros [Size Run]. split; [exact Size|].
  intros Lines Slots Fall. destruct (Run Lines Slots Fall) as [Enter Checked].
  split; [exact Enter|]. exact (carry_rows _ _ _ _ _ _ _ (ordinary_edge _ _ _ _) Checked).
Qed.

Lemma arrival_join pc pre xs rows mid ys more out :
  arrival_segment a code cx table pc pre xs rows (Some mid) ->
  arrival_segment a code cx table (pc + List.length xs) mid ys more out ->
  arrival_segment a code cx table pc pre (xs ++ ys) (rows ++ more) out.
Proof.
  intros [Left First] [Right Second]. split.
  - now rewrite !length_app, Left, Right.
  - rewrite !placed_append, Left, length_app, Nat.add_assoc.
    intros [X Y] [U V] Exit.
    destruct (Second Y V Exit) as [Edge Tail].
    destruct (First X U Edge) as [Start Head]. split; [exact Start|].
    now rewrite arrival_split, Left, Head, Tail.
Qed.

Lemma arrival_weaken pc pre xs rows post less :
  arrival_segment a code cx table pc pre xs rows (Some post) ->
  weaker post less = true ->
  arrival_segment a code cx table pc pre xs rows (Some less).
Proof.
  intros [Len Run] Drop. split; [assumption|].
  intros X U Exit. exact (Run X U (stronger_edge _ _ _ _ Drop Exit)).
Qed.

Lemma arrival_enter pc pre xs rows post more :
  arrival_segment a code cx table pc pre xs rows post ->
  weaker more pre = true ->
  arrival_segment a code cx table pc more xs rows post.
Proof.
  intros [Len Run] Strong. split; [assumption|]. intros X U Exit.
  destruct (Run X U Exit) as [At Done]. split; [|exact Done].
  exact (stronger_edge _ _ _ _ Strong At).
Qed.

End Composition.


(** ## Changing the destination obligation

    The earlier proof of a check stops just before the
    checker learns its result. We apply that proof with
    a temporary row at the exit. Every edge to that row
    can then use the new fact, and every other edge keeps
    its earlier justification. *)

Fixpoint replace_row (table : list (option knowledge)) dest k :=
  match table, dest with
  | [], _ => []
  | _ :: tail, O => Some k :: tail
  | r :: tail, S i => r :: replace_row tail i k
  end.

Lemma replace_elsewhere table dest k pc :
  pc <> dest ->
  nth_error (replace_row table dest k) pc = nth_error table pc.
Proof.
  revert dest pc. induction table as [|r table IH]; intros [|dest] [|pc] Diff;
    try reflexivity; [congruence|]. cbn [replace_row nth_error]. apply IH. congruence.
Qed.

Lemma replace_here table dest k old :
  nth_error table dest = Some old ->
  nth_error (replace_row table dest k) dest = Some (Some k).
Proof.
  revert dest. induction table as [|r table IH]; intros [|dest]; try discriminate.
  - reflexivity.
  - apply IH.
Qed.

Lemma before_replacement table dest k pc rows :
  pc + List.length rows <= dest ->
  placed table pc rows -> placed (replace_row table dest k) pc rows.
Proof.
  revert pc. induction rows as [|r rows IH]; intros pc Bound Here; [exact I|].
  cbn [List.length] in Bound. split.
  - rewrite replace_elsewhere by lia. exact (proj1 Here).
  - apply IH; [lia|exact (proj2 Here)].
Qed.

Lemma unchanged_edge table dest k post target :
  target <> Some dest ->
  checked_edge weaker table post target =
    checked_edge weaker (replace_row table dest k) post target.
Proof.
  destruct target as [pc|]; [|reflexivity]. intro Diff. unfold checked_edge.
  now rewrite replace_elsewhere by congruence.
Qed.

Lemma bridge_rows a code cx table dest k after :
  checked_edge weaker table after (Some dest) = true ->
  (forall post, weaker post k = true ->
    weaker (learn a code dest cx post) after = true) ->
  forall post target,
    checked_edge weaker (replace_row table dest k) post target = true ->
    arrival_edge a code cx table post target = true.
Proof.
  intros Edge Gain post [pc|]; [|discriminate].
  destruct (Nat.eq_dec pc dest) as [->|Other].
  - destruct (edge_accepted _ _ _ _ Edge) as (row & Here & _).
    unfold checked_edge at 1. rewrite (replace_here _ _ _ _ Here).
    intro Supplies. rewrite arrival_edge_at. apply orb_true_iff. right.
    exact (stronger_edge _ _ _ _ (Gain _ Supplies) Edge).
  - rewrite <- unchanged_edge by congruence. apply ordinary_edge.
Qed.

Theorem arrival_gain a code cx table pc k ls rows before after :
  ls <> [] ->
  (placed code pc ls -> forall post, weaker post before = true ->
    weaker (learn a code (pc + List.length ls) cx post) after = true) ->
  segment a code cx (replace_row table (pc + List.length ls) before)
    pc k ls rows (Some before) ->
  arrival_segment a code cx table pc k ls rows (Some after).
Proof.
  intros Nonempty New [Len Old]. split; [exact Len|].
  intros Lines Slots Exit.
  destruct (edge_accepted _ _ _ _ Exit) as (row & Here & _).
  assert (End : checked_edge weaker (replace_row table (pc + List.length ls) before)
    before (Some (pc + List.length ls)) = true).
  { unfold checked_edge. rewrite (replace_here _ _ _ _ Here). apply self_edge. }
  assert (Fits : pc + List.length rows <= pc + List.length ls) by lia.
  destruct (Old Lines (before_replacement _ _ _ _ _ Fits Slots) End) as [Enter All].
  split.
  - rewrite (unchanged_edge table (pc + List.length ls) before); [exact Enter|].
    destruct ls; [contradiction|]. cbn [List.length]. intro Equal. injection Equal. lia.
  - exact (carry_rows _ _ _ _ _ _ _ (bridge_rows _ _ _ _ _ _ _ Exit (New Lines)) All).
Qed.


(** ## Getting permission from a check

    A jump lands just after a label. The final line of
    a check is an instruction, so the failure target
    and the successful continuation are different.
    We keep the old facts at the failure target. *)

Lemma after_instructions code pc ls name :
  placed code pc ls -> Forall instruction_only ls -> ls <> [] ->
  label_pc code name <> Some (pc + List.length ls).
Proof.
  intros Here Ins Nonempty.
  assert (Len : 0 < List.length ls) by (destruct ls; [contradiction|cbn; lia]).
  set (i := List.length ls - 1).
  assert (InRange : nth_error ls i <> None) by (apply nth_error_Some; unfold i; lia).
  destruct (nth_error ls i) as [l|] eqn:Last; [|contradiction].
  pose proof (placed_instructions _ _ _ Here i l Last) as At.
  apply Forall_forall with (x := l) in Ins; [|exact (nth_error_In _ _ Last)].
  replace (pc + List.length ls) with (S (pc + i)) by (unfold i; lia).
  destruct l; try contradiction. exact (Amd64LoopPredecessor.no_label_inside _ _ _ _ _ _ At).
Qed.

Lemma guard_nonempty cx side n r al : guard_lines cx side n r al <> [].
Proof.
  unfold guard_lines. destruct side as [[]|]; cbn [Amd64Access.aligned_check heap_check].
  all: cbv beta iota zeta delta
    [access_check upper_check write_check align_check ck_align ck_write ck_size].
  all: repeat match goal with
       | |- context [if ?c then _ else _] => destruct c
       end; discriminate.
Qed.

Lemma stronger_grant a code cx dest k root start g :
  guard_before code dest cx g = true ->
  supplied a root = true ->
  known_reg (words k) RCX = Some (Origin root 0) ->
  known_reg (words k) RAX = Some start ->
  justifies k root start g = true ->
  forall post, weaker post k = true ->
    weaker (learn a code dest cx post)
      (grant k (Span root start (test_size g) (test_need g) (test_align g))) = true.
Proof.
  intros Guard Supplied Lower Address Ready post Strong.
  apply knowledge_order in Strong as [[Regs Slots] Claims].
  assert (Prior : justifies post root start g = true).
  { unfold justifies in *. destruct (test_side g); [|reflexivity].
    rewrite existsb_exists in *. destruct Ready as (c & Here & Checked).
    exists c. split; [now apply Claims|exact Checked]. }
  pose proof (guard_claim a code dest cx post root start g Guard Supplied
    (Regs _ _ Lower) (Regs _ _ Address) Prior) as Present.
  destruct (learned_extends a code dest cx post) as [Words More].
  apply knowledge_order. split.
  - rewrite <- Words. exact (conj Regs Slots).
  - intros c [<-|Old]; [exact Present|]. now apply More, Claims.
Qed.

Theorem arrival_guard_at a code cx table pc k root start side n r al :
  supported_check n al ->
  supplied a root = true ->
  known_reg (words k) RCX = Some (Origin root 0) ->
  known_reg (words k) RAX = Some start ->
  known_reg (words k) RDX = None ->
  justifies k root start (GuardTest side n r al) = true ->
  let kind := mkKind n (rights_write r) al in
  let lines := guard_lines cx side n r al in
  placed code pc lines ->
  checked_edge weaker table k (label_pc code (check_fail_label cx kind)) = true ->
  arrival_segment a code cx table pc k lines (guard_rows k root cx side n r al)
    (Some (grant k (Span root start n r al))).
Proof.
  intros Supported Supplied Lower Address Scratch Prior kind lines Placed Handler.
  pose proof (guard_nonempty cx side n r al) as Exists.
  apply (arrival_gain _ _ _ _ _ _ _ _ k _ Exists).
  - intro Here. apply (stronger_grant _ _ _ _ _ _ _ (GuardTest side n r al));
      [|exact Supplied|exact Lower|exact Address|exact Prior].
    apply guard_before_spec. split; [exact Supported|].
    exists pc. split; [reflexivity|now apply placed_instructions].
  - rewrite (unchanged_edge table (pc + List.length lines) k) in Handler.
    + exact (proj1 (guarded_segment _ _ _ _ _ _ _ _ _ _ _ _ Supported Supplied
        Lower Address Scratch Prior Placed Handler)).
    + exact (after_instructions _ _ _ _ Placed (guard_instructions _ _ _ _ _) Exists).
Qed.


Lemma arrival_when_placed a code cx table pc pre ls rows out :
  List.length rows = List.length ls ->
  (placed code pc ls -> arrival_segment a code cx table pc pre ls rows out) ->
  arrival_segment a code cx table pc pre ls rows out.
Proof.
  intros Size Run. split; [exact Size|]. intro Here. exact (proj2 (Run Here) Here).
Qed.

Theorem arrival_guard a code cx table pc k root start side n r al :
  supported_check n al ->
  supplied a root = true ->
  known_reg (words k) RCX = Some (Origin root 0) ->
  known_reg (words k) RAX = Some start ->
  known_reg (words k) RDX = None ->
  justifies k root start (GuardTest side n r al) = true ->
  checked_edge weaker table k
    (label_pc code (check_fail_label cx (mkKind n (rights_write r) al))) = true ->
  arrival_segment a code cx table pc k (guard_lines cx side n r al)
    (guard_rows k root cx side n r al) (Some (grant k (Span root start n r al))).
Proof.
  intros Supported Supplied Lower Address Scratch Prior Handler.
  apply arrival_when_placed.
  - apply guard_rows_size.
  - intro Here. exact (arrival_guard_at _ _ _ _ _ _ _ _ _ _ _ _
      Supported Supplied Lower Address Scratch Prior Here Handler).
Qed.


(** ## A branch cannot borrow the check

    A named jump resumes just after a label. At that
    position the preceding line cannot be the final
    test of a bounds check. The new comparison must
    give exactly the same answer as the old one. *)

Theorem jump_adds_nothing a code cx k name pc :
  label_pc code name = Some pc -> learn a code pc cx k = k.
Proof.
  intro Found. destruct (Amd64LoopPredecessor.label_pc_source _ _ _ Found)
    as (i & -> & Label).
  assert (Before : preceding_target code (S i) = None).
  { unfold preceding_target. replace (S i - 1) with i by lia. now rewrite Label. }
  unfold learn, nonzero_before, find_guard, guard_candidates.
  rewrite Before. destruct (known_reg (words k) RCX) as [[root delta]|]; [|reflexivity].
  now destruct ((delta =? 0)%Z && supplied a root).
Qed.

Corollary jump_requires_all a code cx table k name :
  arrival_edge a code cx table k (label_pc code name) =
  checked_edge weaker table k (label_pc code name).
Proof.
  destruct (label_pc code name) as [pc|] eqn:Found; [|reflexivity].
  now rewrite arrival_edge_at, (jump_adds_nothing _ _ _ _ _ _ Found), orb_diag.
Qed.
