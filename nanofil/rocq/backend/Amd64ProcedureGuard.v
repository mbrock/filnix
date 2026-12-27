(** We read the authority for an access from a complete AMD64
    trace. A taken branch can skip the guard entirely. But it
    cannot land on a line without a label. If the machine
    reaches the start of the access, the guard must have run
    and the pointer in the trace must have permission.

    This argument uses the procedure runner for forward branches.
    We assume that the pointer words and the object header match
    the IR just before the guard. The caller does not have to
    supply an execution of the guard or of the preceding code. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Layout EmitInst Amd64Word Amd64Machine
  Amd64Checks Amd64Access Amd64Flow Amd64Guarded Amd64Procedure
  Amd64ProcedureFlow.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## A branch from earlier in the procedure

    The assembler gives a branch a symbolic target. Until the
    machine sees the target label, it skips every instruction.
    A guard defines no such label. *)

Definition no_labels (ls : list line) := forall dst, avoids dst ls = true.

Lemma guard_no_labels cx side n rights al :
  no_labels (guard_lines cx side n rights al).
Proof.
  intros dst. unfold guard_lines. destruct side as [[]|];
    cbn [aligned_check heap_check].
  all: cbv beta iota zeta delta
    [access_check upper_check write_check align_check ck_align ck_write ck_size].
  all: repeat match goal with
       | |- context [if ?c then _ else _] => destruct c
       end; reflexivity.
Qed.

Definition skipped_entry i body tr :=
  forall initial tail, body = initial ++ tail -> no_labels initial ->
    silent_between i (past i initial) tr.

Lemma jumped_over rt hs i target s body rest why t tr :
  run_from rt hs (body ++ rest) i (Some target) s = Some (why,t,tr) ->
  skipped_entry i body tr.
Proof.
  intros Run initial tail -> NoLabel. rewrite <- app_assoc in Run.
  rewrite skip_lines in Run by apply NoLabel.
  intros j v Member. right.
  exact (proj1 (trace_from _ _ _ _ _ _ _ _ _ Run _ _ Member)).
Qed.

Lemma earlier_silent i start limit earlier later :
  inside i start earlier -> silent_between start limit later ->
  silent_between start limit (earlier ++ later).
Proof.
  intros Bound Absent j v Member. apply in_app_or in Member as [Old|New].
  - left. exact (proj2 (Bound _ _ Old)).
  - exact (Absent j v New).
Qed.

Lemma before_later s earlier later i start limit :
  inside i start earlier -> start <= limit ->
  before_line limit s (earlier ++ later) =
    before_line limit (state_after s earlier) later.
Proof.
  intros Bound Order. revert s. induction earlier as [|[k t] earlier IH]; intro s.
  - reflexivity.
  - assert (Lt : (k <? limit) = true).
    { apply Z.ltb_lt. specialize (Bound _ _ (or_introl eq_refl)). lia. }
    cbn [before_line state_after app]. rewrite Lt. apply IH.
    intros x u Member. exact (Bound _ _ (or_intror Member)).
Qed.

(** ## The guard in a running procedure

    We distinguish a jump over the guard from a jump out of
    the guard. On failure the entire raw sequence is absent
    from the trace, including any code after internal labels.
    On success we read the operand address from the trace
    immediately before entering the raw sequence. *)

Definition guard_result prefix raw i s tr m a base c n rights al x need :=
  let first := past i prefix in
  let u := before_line first s tr in
  (silent_between i first tr /\ skipped_entry first raw tr) \/
  match access_res m a c n rights al with
  | Some (RVal _) =>
      get_reg S64 RAX u = a /\ get_reg S64 RCX u = base /\
      bytes u = bytes (before_line i s tr) /\ authorized m c x need u
  | Some (RTrap _) => silent_between first (past first raw) tr
  | _ => False
  end.

Local Lemma inside_before i start finish events :
  inside i start events -> start <= finish -> inside i finish events.
Proof.
  intros Bound Order j v Member. specialize (Bound _ _ Member). lia.
Qed.

Theorem guarded_trace rt hs entry pre prefix raw rest s why v tr
    failure m a base c n rights al x need :
  let i := past 0 pre in
  let u := before_line i s tr in
  no_labels prefix -> Forall shared_line prefix ->
  guarded rt (advance hs pre) u prefix raw failure m a base c n rights al x need ->
  run_procedure rt hs entry (pre ++ prefix ++ raw ++ rest) s = Some (why,v,tr) ->
  guard_result prefix raw i s tr m a base c n rights al x need.
Proof.
  intros i u NoLabel Shared Guard Run.
  destruct (split_procedure rt hs pre (prefix ++ raw ++ rest) 0 (Some entry) s _ _ _ Run)
    as [Done|(before & after & dst & Cat & Bound & Next)].
  - left. split.
    + intros j t Member. left. exact (proj2 (Done _ _ Member)).
    + intros front tail Split _ j t Member. left.
      specialize (Done _ _ Member). pose proof (past_monotone i prefix). unfold i in *. lia.
  - fold i in Bound, Next. fold u in Next.
    destruct dst as [label|].
    + rewrite (skip_lines _ _ _ _ _ _ _ (NoLabel label)) in Next.
      left. rewrite Cat. split.
      * apply (earlier_silent 0); [exact Bound|].
        intros j t Member. right. exact (proj1 (trace_from _ _ _ _ _ _ _ _ _ Next _ _ Member)).
      * intros front tail Split Unnamed. apply (earlier_silent 0).
        -- exact (inside_before _ _ _ _ Bound (past_monotone i prefix)).
        -- exact (jumped_over _ _ _ _ _ _ _ _ _ _ Next _ _ Split Unnamed).
    + right. destruct Guard as (t & Keep & Bytes & A & B & Decision).
      destruct (access_res m a c n rights al) as [[[]|reason|reason]|]; try contradiction.
      * destruct Decision as (Pass & Permission & Continue).
        destruct (forward_procedure _ _ _ _ _ _ _ i Shared Pass) as (events & Taken & End).
        pose proof (proj1 (executed_prefix _ _ _ _ _ _ _ _ _ _ _ Taken End Next)) as AtRaw.
        assert (Earlier : u = state_after s before).
        { unfold u. rewrite Cat. exact (before_append _ _ _ _ _ _ Bound
            (trace_from _ _ _ _ _ _ _ _ _ Next)). }
        assert (Actual : before_line (past i prefix) s tr = t).
        { rewrite Cat, (before_later _ _ _ _ _ _ Bound (past_monotone i prefix)), <- Earlier.
          exact AtRaw. }
        rewrite Actual. exact (conj A (conj B (conj Bytes Permission))).
      * destruct Decision as (Fail & Avoid & Escape).
        destruct (forward_procedure _ _ _ _ _ _ _ i Shared Fail) as (events & Taken & End).
        rewrite Cat. apply (earlier_silent 0).
        -- exact (inside_before _ _ _ _ Bound (past_monotone i prefix)).
        -- eapply skipped_interval; eassumption.
Qed.

(** Observing an instruction before the first internal label
    rules out both ways of skipping the entry. This includes
    every instruction of a raw sequence without labels. *)
Definition entered_raw (i : Z) (raw : list line) (tr : procedure_trace) :=
  exists initial tail j t,
    raw = initial ++ tail /\ no_labels initial /\
    In (j,t) tr /\ i <= j < past i initial.

Theorem raw_entry_authorized prefix raw i s tr m a base c n rights al x need :
  let first := past i prefix in
  let u := before_line first s tr in
  guard_result prefix raw i s tr m a base c n rights al x need ->
  entered_raw first raw tr ->
  access_res m a c n rights al = Some ok /\
  get_reg S64 RAX u = a /\ get_reg S64 RCX u = base /\
  bytes u = bytes (before_line i s tr) /\ authorized m c x need u.
Proof.
  intros first u Cases (initial & tail & j & t & Eq & NoLabel & InTr & Range).
  destruct Cases as [[_ Jump]|Verdict].
  - unfold first in Range. destruct (Jump initial tail Eq NoLabel j t InTr); lia.
  - destruct (access_res m a c n rights al) as [[[]|reason|reason]|]; try contradiction.
    + split; [reflexivity|exact Verdict].
    + fold first in Verdict. specialize (Verdict _ _ InTr). rewrite Eq, past_app in Verdict.
      pose proof (past_monotone (past first initial) tail). lia.
Qed.

Lemma entered_first i op suffix args rest tr t :
  In (i,t) tr -> entered_raw i (Ins op suffix args :: rest) tr.
Proof.
  intro Found. exists [Ins op suffix args],rest,i,t.
  split; [reflexivity|]. split; [intro; reflexivity|]. split; [exact Found|].
  unfold past. cbn [List.length Z.of_nat]. lia.
Qed.
