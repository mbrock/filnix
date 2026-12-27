(** The optimizer can borrow bounds from earlier checks or
    capture a loop's bounds at entry. The AMD64 backend uses
    the current pointer for a full check in each of these
    cases. We record which original instructions can produce
    that check, so the proof map can name the optimization
    even when two checks emit the same assembly. *)

From Stdlib Require Import List ZArith Bool.
From Nanofil Require Import Term Syntax Cfg Validate Evidence.
From Backend Require Fuse.
Import ListNotations.

(** ## The input of a full check

    A [[check_ahead|scheduled check]] keeps its arguments.
    A [[renew|renewal]] names the current pointer last, while
    a guarded renewal or a [[limit]] check names it first. *)

Inductive rechecked (q : name) (lo hi : Z) (r : rights) (al : Z) : inst -> list value -> Prop :=
| Widened own args :
    rechecked q lo hi r al (Let q A (CheckAhead lo hi r al own) args) args
| Renewed earlier p :
    rechecked q lo hi r al (Let q A (Renew lo hi r al) [Tmp earlier;p]) [p]
| Between earlier later p :
    rechecked q lo hi r al (Let q A (RenewHull lo hi r al) [Tmp earlier;Tmp later;p]) [p]
| Guarded p g :
    rechecked q lo hi r al (Let q A (RenewIf lo hi r al) [p;Tmp g]) [p]
| Limited p u :
    rechecked q lo hi r al (Let q A (CheckLimit lo hi r al) [p;Tmp u]) [p].

Theorem prepared_cases i :
  Fuse.prepared_check i = i \/
  exists q lo hi r al args, Fuse.prepared_check i = Let q A (Check lo hi r al) args /\
    rechecked q lo hi r al i args.
Proof.
  destruct i as [q k o args| | | | | | | | | | ]; try now left.
  destruct k; try now left. destruct o; try now left.
  1: right; do 6 eexists; split; [reflexivity|constructor].
  all: destruct args as [|a [|b [|c [|d rest]]]]; try now left.
  all: destruct a; try (left; reflexivity); destruct b; try (left; reflexivity).
  all: right; do 6 eexists; split; [reflexivity|constructor].
Qed.

(** The [[validator]] records the same authority for reuse
    after either form of the check. *)
Lemma prepared_fact i : check_fact (Fuse.prepared_check i) = check_fact i.
Proof.
  destruct (prepared_cases i) as [->|(q & lo & hi & r & al & args & -> & Kind)];
    [reflexivity|destruct Kind; reflexivity].
Qed.

(** All other instructions in the prepared block came from
    the original block unchanged. *)
Lemma prepared_member ins raw :
  In raw (Fuse.prepared_insts ins) ->
  (forall q lo hi r al args, raw <> Let q A (Check lo hi r al) args) ->
  In raw ins.
Proof.
  unfold Fuse.prepared_insts. rewrite in_flat_map. intros (i & At & Here) Other.
  assert (Kept : Fuse.prepared_check i = raw).
  { destruct i; try contradiction; now destruct Here as [<-|[]]. }
  destruct (prepared_cases i) as [Same|(q & lo & hi & r & al & args & Full & _)].
  - now rewrite <- Kept, Same.
  - exfalso. apply (Other q lo hi r al args). congruence.
Qed.
