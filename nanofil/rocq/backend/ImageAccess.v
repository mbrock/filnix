(** One IR state must justify all the bytes that an instruction
    attempts to access. We follow the allocator back to that state
    before we inspect any individual memory operand. *)
From Stdlib Require Import List ZArith Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64Procedure
  Amd64File Located LocatedAllocation Gimso OpenLocated SelectRep SelectFile SelectDriver.
From Backend Require SelectFamilies SelectRuntime OpenIR.

Lemma audit E w md ge {rt code} (a : addresses rt code) c p u l :
  validated md -> (plain_module md /\ no_dropped_reads md) -> environment_of md rt ge ->
  SelectRuntime.ready w md c -> open_reached E md ge c l ->
  (forall op suf args, nth_error code p = Some (Ins op suf args) ->
    permitted FileCall.owned a (layout_of md) c l u (Ins op suf args)) ->
  recognised code p /\ exists ir, ir_reaches E ge c ir /\ forall access,
    amd64_attempts a p u access -> owns FileCall.owned rt code c ir u access \/ capability_permits ir access.
Proof.
  intros Valid [Plain Reads] Env Ready (fuel & init & first & _ & Start & Path) Permit.
  split.
  - intros op suf args At. destruct (Permit _ _ _ At) as (o & Decode & _). now exists o.
  - destruct (open_allocated_sound E md Valid Plain Reads ge _ _ _ _ _ _
      (proj1 (environment_base _ _ _ Env)) (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))) Start l Path)
      as (ir & Reach & Match & Cut & _).
    exists ir. split.
    { destruct Start as (fr & st & Frame & _ & -> & _). exists fr,fuel. now split. }
    intros access (op & suffix & args & effect & At & Decode & Touch).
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
