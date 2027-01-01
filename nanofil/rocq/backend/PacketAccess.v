(** One IR state must justify all the bytes that an instruction
    attempts to access. We follow the allocator back to that state
    before we inspect any individual memory operand. *)
From Stdlib Require Import List ZArith Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64Procedure
  Amd64File Located LocatedAllocation Gimso OpenLocated SelectRep SelectFile SelectDriver.
From Backend Require SelectFamilies SelectRuntime OpenIR BufferEntry.

Lemma matched owned lo {rt code} (a : addresses rt code) c p u l ir :
  LocatedAllocation.matches lo ir l -> snapshot_agrees lo ir l ->
  (forall op suf args, nth_error code p = Some (Ins op suf args) ->
    permitted owned a lo c l u (Ins op suf args)) ->
  recognised code p /\ forall access,
    amd64_attempts a p u access -> owns owned rt code c ir u access \/ capability_permits ir access.
Proof.
  intros Match Cut Permit. split.
  - intros op suf args At. destruct (Permit _ _ _ At) as (o & Decode & _). now exists o.
  - intros access (op & suffix & args & effect & At & Decode & Touch).
    destruct (Permit _ _ _ At) as (o & Dec & Operands).
    rewrite Decode in Dec. injection Dec as <-.
    destruct (Operands _ _ _ Touch) as [Own|[Cache|(_ & _ & Access)]].
    + left. left. destruct Match as (_ & _ & Mem & _). rewrite Mem. exact Own.
    + left. right. destruct access. destruct Cache as [A|[A|[A|A]]]; auto 6.
    + destruct Access as [Operand|Other].
      { right. left. exact (access_matches _ _ _ _ _ _ Match Operand). }
      destruct Match as ((Fn & _ & _ & Point) & _ & Mem & _ & Use).
      destruct Other as [Snapshot|[Cursor|Header]].
      * right. right. cbn zeta. rewrite Fn,Point,Mem. left.
        destruct Snapshot as (R & Width & Var & label & b & i & AtEntry & Binding & Rest).
        split; [exact R|]. split; [exact Width|]. split; [exact Var|]. exists label,b,i.
        split; [exact AtEntry|]. split; [now rewrite <- (Cut label AtEntry Var)|exact Rest].
      * right. right. cbn zeta. rewrite Fn,Point,Mem. right.
        destruct Cursor as (R & label & d & k & q & rest & j & ptr & x & next & Here & Binding & Rest).
        split; [exact R|]. exists label,d,k,q,rest,j,ptr,x,next. split; [exact Here|]. split; [|exact Rest].
        rewrite <- (Use _ q (loses_same _ _)); [exact Binding|rewrite Here; now left].
      * left. right. right. right. right. right. cbn zeta. rewrite Fn,Point.
        destruct Header as (R & q & raw & cap & b & Test & Binding & Rest).
        split; [exact R|]. exists q,raw,cap,b. split; [exact Test|]. split; [|exact Rest].
        rewrite <- (Use _ q (loses_same _ _)); [exact Binding|now apply (SelectTerms.checked_use _ _ _ Test)].
Qed.

Lemma audit E md ge {rt code} (a : addresses rt code) c p u l :
  validated md -> (plain_module md /\ no_dropped_reads md) -> environment_of md rt ge ->
  In (IFunc (call_function c)) md -> open_reached E md ge c l ->
  (forall op suf args, nth_error code p = Some (Ins op suf args) ->
    permitted BufferEntry.owned a (layout_of md) c l u (Ins op suf args)) ->
  recognised code p /\ exists ir, ir_reaches E ge c ir /\ forall access,
    amd64_attempts a p u access -> owns BufferEntry.owned rt code c ir u access \/ capability_permits ir access.
Proof.
  intros Valid [Plain Reads] Env Ready (fuel & init & first & _ & Start & Path) Permit.
  destruct (open_allocated_sound E md Valid Plain Reads ge _ _ _ _ _ _
    (proj1 (environment_base _ _ _ Env)) Ready Start l Path) as (ir & Reach & Match & Cut & _).
  destruct (matched _ _ a c p u l ir Match Cut Permit) as [Known Safe].
  split; [exact Known|]. exists ir. split; [|exact Safe].
  destruct Start as (fr & st & Frame & _ & -> & _). exists fr,fuel. now split.
Qed.
