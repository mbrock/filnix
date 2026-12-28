(** We explain when the compiler theorem covers
    a file. If a global name or a function falls
    outside the theorem, we report the first item
    where this happens. A refusal here says nothing
    about whether the resulting assembly is safe. *)

From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Amd64EmitGlobals Amd64WordRecognize
  Amd64WordDecide Amd64WordFile Amd64WordPipeline.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Inductive obstacle :=
| GlobalSpelling
| InstructionSet
| BlockCount
| Encoding.

Definition item_obstacle it :=
  if clear_item it then
    match it with
    | IFunc f =>
        if native_word f then
          if (Zlength (fn_blocks f) <? 2 ^ 40)%Z then
            if fits_blocks f then None else Some Encoding
          else Some BlockCount
        else Some InstructionSet
    | _ => None
    end
  else Some GlobalSpelling.

Lemma item_obstacle_spec it :
  item_obstacle it = None <-> encodable_item it = true /\ clear_item it = true.
Proof.
  unfold item_obstacle. destruct (clear_item it); [|intuition discriminate].
  destruct it as [f| | |]; try easy.
  cbn [encodable_item]. unfold encodable_word.
  destruct (native_word f), (Zlength _ <? 2 ^ 40)%Z, (fits_blocks f); intuition discriminate.
Qed.

(** ## The first obstacle

    A successful scan establishes all source
    conditions. A failed scan gives both the
    offending item and evidence that all the
    preceding items passed. *)

Fixpoint first_obstacle items start :=
  match items with
  | [] => None
  | it :: rest =>
      match item_obstacle it with
      | Some why => Some (start,why)
      | None => first_obstacle rest (S start)
      end
  end.

Theorem coverage_spec md start :
  first_obstacle md start = None <-> word_file_test md = true.
Proof.
  revert start. induction md as [|it rest IH]; intro start; [easy|].
  assert (Scan : first_obstacle (it :: rest) start = None <->
    item_obstacle it = None /\ first_obstacle rest (S start) = None).
  { cbn [first_obstacle]. destruct (item_obstacle it); intuition discriminate. }
  rewrite Scan, IH, item_obstacle_spec.
  unfold word_file_test, clear_globals. cbn [forallb]. rewrite !andb_true_iff. tauto.
Qed.

Lemma obstacle_position md start at_item why :
  first_obstacle md start = Some (at_item,why) ->
  exists pre it rest, md = pre ++ it :: rest /\
    at_item = start + List.length pre /\ word_file_test pre = true /\
    item_obstacle it = Some why.
Proof.
  revert start. induction md as [|it md IH]; intro start; [discriminate|].
  cbn [first_obstacle]. destruct (item_obstacle it) as [issue|] eqn:Here.
  - intro Done. injection Done as <- <-. exists [],it,md.
    cbn [List.length]. rewrite Nat.add_0_r. repeat split. exact Here.
  - intro Done. destruct (IH _ Done) as (pre & next & tail & -> & Pos & Good & Cause).
    exists (it :: pre),next,tail. split; [reflexivity|]. split.
    + cbn [List.length]. now rewrite Nat.add_succ_r, <- Nat.add_succ_l.
    + split; [|exact Cause]. apply (coverage_spec _ 0).
      cbn [first_obstacle]. rewrite Here. now apply coverage_spec.
Qed.
