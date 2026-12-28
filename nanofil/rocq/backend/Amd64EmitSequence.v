(** A sequence of instructions can sit between any two
    labels, including two adjacent labels. We record
    what the first row requires and what the sequence
    supplies if it falls through. This lets several
    incoming edges share one certificate. *)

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
  Amd64AuditOperand Amd64EmitSpan Amd64AuditArrival Amd64EmitBounds Amd64EmitHalf Amd64EmitPair Amd64EmitLinks
  Amd64EmitGraph Amd64EmitArrival.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.

(** ## What the first row needs

    A nonempty sequence starts with a row. If the
    emitter omits the entire sequence, the incoming
    facts must serve the continuation directly. A
    sequence that cannot fall through must contain
    an instruction. *)

Definition first_requirement (rows : list (option knowledge)) next :=
  match rows with [] => next | k :: _ => k end.

Definition enters pre rows next :=
  match first_requirement rows next with
  | Some k => weaker pre k = true
  | None => False
  end.

Record sequence_ok a code cx table pre ls rows out : Prop := {
  only_instructions : Forall instruction_only ls;
  supplies_first : enters pre rows out;
  sequence_rows : forall pc, arrival_segment a code cx table pc pre ls rows out
}.

Lemma entry_join pre rows mid more out :
  enters pre rows (Some mid) -> enters mid more out -> enters pre (rows ++ more) out.
Proof.
  destruct rows as [|r rows]; [|auto].
  unfold enters. cbn [app first_requirement].
  destruct (first_requirement more out); [apply weaken_again|auto].
Qed.

Lemma entry_less pre rows post less :
  enters pre rows (Some post) -> weaker post less = true -> enters pre rows (Some less).
Proof. destruct rows; [apply weaken_again|auto]. Qed.

Lemma entry_more pre rows post more :
  weaker more pre = true -> enters pre rows post -> enters more rows post.
Proof.
  unfold enters. destruct (first_requirement rows post); [apply weaken_again|auto].
Qed.

Lemma entry_closed pre rows out : enters pre rows None -> enters pre rows out.
Proof. destruct rows; [contradiction|auto]. Qed.

(** ## Composing the sequences

    Concatenation uses the postcondition of the first
    sequence as the precondition of the second. Either
    end can discard unnecessary register origins and
    permissions. *)

Section Compose.
Context (a : call_bounds) (code : list line) (cx : ctx) (table : list (option knowledge)).

Lemma sequence_nil k : sequence_ok a code cx table k [] [] (Some k).
Proof.
  constructor; [constructor|apply self_edge|].
  intro pc. apply ordinary_segment. apply segment_nil.
Qed.

Lemma sequence_join pre xs rows mid ys more out :
  sequence_ok a code cx table pre xs rows (Some mid) ->
  sequence_ok a code cx table mid ys more out ->
  sequence_ok a code cx table pre (xs ++ ys) (rows ++ more) out.
Proof.
  intros [Left Head First] [Right Tail Second]. constructor.
  - now apply Forall_app.
  - exact (entry_join _ _ _ _ _ Head Tail).
  - intro pc. eapply arrival_join; [apply First|apply Second].
Qed.

Lemma sequence_weaken pre xs rows post less :
  sequence_ok a code cx table pre xs rows (Some post) ->
  weaker post less = true ->
  sequence_ok a code cx table pre xs rows (Some less).
Proof.
  intros [Inst Head Run] Drop. constructor; [exact Inst|exact (entry_less _ _ _ _ Head Drop)|].
  intro pc. exact (arrival_weaken _ _ _ _ _ _ _ _ _ _ (Run pc) Drop).
Qed.

Lemma sequence_enter pre xs rows post more :
  sequence_ok a code cx table pre xs rows post ->
  weaker more pre = true ->
  sequence_ok a code cx table more xs rows post.
Proof.
  intros [Inst Head Run] Strong. constructor; [exact Inst|exact (entry_more _ _ _ _ Strong Head)|].
  intro pc. exact (arrival_enter _ _ _ _ _ _ _ _ _ _ (Run pc) Strong).
Qed.

Lemma sequence_closed pre xs rows out :
  sequence_ok a code cx table pre xs rows None ->
  sequence_ok a code cx table pre xs rows out.
Proof.
  intros [Inst Head Run]. constructor; [exact Inst|exact (entry_closed _ _ _ Head)|].
  intro pc. destruct (Run pc) as [Size Check].
  split; [exact Size|]. intros Lines Slots _. exact (Check Lines Slots I).
Qed.

Lemma sequence_plain pre ls rows out :
  Forall instruction_only ls -> enters pre rows out ->
  (forall pc, segment a code cx table pc pre ls rows out) ->
  sequence_ok a code cx table pre ls rows out.
Proof.
  intros Inst Start Run. constructor; [exact Inst|exact Start|].
  intro pc. apply ordinary_segment. apply Run.
Qed.

Lemma sequence_one pre l out :
  instruction_only l ->
  (forall pc, segment a code cx table pc pre [l] [Some pre] out) ->
  sequence_ok a code cx table pre [l] [Some pre] out.
Proof.
  intros Inst Run. apply sequence_plain; [now constructor|apply self_edge|exact Run].
Qed.

End Compose.


(** ## Lists of labels

    We put a label at every branch destination. The
    following instructions run until the next label or
    the end of the function. An empty list of labels
    simply leaves the requested continuation in place. *)

Definition node name pre body rows := Fragment name pre body rows [].

Definition next_start fs out :=
  match fs with [] => out | f :: _ => Some (frag_start f) end.

Fixpoint sequence_chain a code cx table fs out :=
  match fs with
  | [] => True
  | f :: tail =>
      frag_gap f = [] /\
      sequence_ok a code cx table (frag_start f) (frag_body f) (frag_rows f)
        (next_start tail out) /\
      sequence_chain a code cx table tail out
  end.

Lemma next_append fs gs out :
  next_start (fs ++ gs) out = next_start fs (next_start gs out).
Proof. now destruct fs. Qed.

Lemma chain_append a code cx table fs gs out :
  sequence_chain a code cx table (fs ++ gs) out <->
  sequence_chain a code cx table fs (next_start gs out) /\
  sequence_chain a code cx table gs out.
Proof.
  induction fs as [|f fs IH]; cbn [app sequence_chain]; [tauto|].
  rewrite next_append, IH. tauto.
Qed.

Lemma one_node a code cx table name pre ls rows out :
  sequence_ok a code cx table pre ls rows out ->
  sequence_chain a code cx table [node name pre ls rows] out.
Proof. intro Run. exact (conj eq_refl (conj Run I)). Qed.

Lemma start_node a code cx table name pre ls rows fs out :
  sequence_ok a code cx table pre ls rows (next_start fs out) ->
  sequence_chain a code cx table fs out ->
  sequence_chain a code cx table (node name pre ls rows :: fs) out.
Proof. intros Head Tail. exact (conj eq_refl (conj Head Tail)). Qed.

Lemma chain_member a code cx table fs out f :
  sequence_chain a code cx table fs out -> In f fs ->
  frag_gap f = [] /\ Forall instruction_only (frag_body f) /\
  List.length (frag_rows f) = List.length (frag_body f).
Proof.
  induction fs as [|g fs IH]; [contradiction|].
  intros [Empty [[Inst _ Run] More]] [<-|Here]; [|now apply IH].
  exact (conj Empty (conj Inst (proj1 (Run 0)))).
Qed.

Lemma sequence_size a code cx table fs out :
  sequence_chain a code cx table fs out ->
  List.length (flat_map (fragment_rows frag_rows) fs) =
  List.length (flat_map fragment_code fs).
Proof.
  induction fs as [|f fs IH]; [reflexivity|].
  intros [Empty [[Inst _ Run] Tail]]. cbn [flat_map fragment_rows fragment_code List.length].
  rewrite !length_app, (IH Tail). f_equal.
  unfold fragment_rows, fragment_code. cbn [List.length].
  now rewrite !length_app, blanks_length, (proj1 (Run 0)).
Qed.
