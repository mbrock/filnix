(** Which instructions still need a selection proof after the compiler
    has produced a file? The driver flattens its plans and drops missing
    entries. We recover each function at its original index so that a
    missing entry cannot hide an unproved call to setjmp. *)
From Stdlib Require Import List Bool Arith.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Plan Layout Emit Regs Amd64StaticUsesLines
  Amd64Survives Amd64Compiled SelectLayout SelectDriver.
Import ListNotations.

(** A private entry needs a separate proof only when the emitter
    generates a shim. A block label needs one when an edge targets it.
    Even an empty block has a terminator. *)
Definition required f pl a :=
  a = Entry \/ (has_private_entry (entry_plan f pl) = true /\ a = PrivateEntry) \/
  exists n eb, nth_error (allocated_blocks pl) n = Some eb /\
    ((targeted f eb = true /\ a = BlockEntry n eb) \/
     (exists k op, nth_error (eb_insts eb) k = Some op /\ a = Instruction n eb k op) \/
     a = Terminator n eb).

Lemma actions i f pl rc x : In x (function_items i f pl rc) <->
  exists a, x = Item i f pl rc a /\ required f pl a.
Proof.
  unfold function_items. cbn zeta. split.
  - intros [<-|More]; [exists Entry; split; [reflexivity|now left]|].
    apply in_app_iff in More as [Private|Blocks].
    + destruct (has_private_entry _) eqn:Flag; [|contradiction]. destruct Private as [<-|[]].
      exists PrivateEntry. split; [reflexivity|right; left; now split].
    + apply numbered_in in Blocks as (n & eb & At & Here). cbn [Nat.add] in Here.
      apply in_app_iff in Here as [Label|Rest].
      * destruct (targeted _ _) eqn:Target; [|contradiction]. destruct Label as [<-|[]].
        exists (BlockEntry n eb). split; [reflexivity|]. right. right. exists n,eb. split; [exact At|left; now split].
      * apply in_app_iff in Rest as [Ops|[<-|[]]].
        -- apply numbered_in in Ops as (k & op & Op & [<-|[]]).
           exists (Instruction n eb k op). split; [reflexivity|]. right. right. exists n,eb. split; [exact At|].
           right. left. exists k,op. now split.
        -- exists (Terminator n eb). split; [reflexivity|]. right. right. exists n,eb. split; [exact At|].
           right. now right.
  - intros (a & -> & [->|[[Flag ->]|(n & eb & At & Choice)]]); [now left| |].
    + right. apply in_app_iff. left. rewrite Flag. now left.
    + right. apply in_app_iff. right. apply numbered_in. exists n,eb. split; [exact At|].
      cbn [Nat.add]. rewrite !in_app_iff. destruct Choice as [[Target ->]|[(k & op & Op & ->)| ->]].
      * left. rewrite Target. now left.
      * right. left. apply numbered_in. exists k,op. split; [exact Op|now left].
      * right. right. now left.
Qed.

(** Each module item occupies one slot in the driver's list, including
    data and aliases. Those slots keep the same numbers as the output. *)
Lemma slot md i it : nth_error md i = Some it ->
  nth_error (pieces md) i = Some (items_of (Abi.module_symbols md) i it).
Proof.
  unfold pieces. generalize (Abi.module_symbols md). intro sy.
  replace (items_of sy i it) with (items_of sy (0+i) it) by reflexivity.
  generalize 0. revert md. induction i as [|i IH]; intros [|x xs] k At; try discriminate.
  - injection At as <-. now rewrite Nat.add_0_r.
  - cbn [numbered app nth_error]. rewrite Nat.add_succ_r. exact (IH xs (S k) At).
Qed.

Section File.
Context {md : Syntax.module} {os : list (list (list line))}.
Hypothesis Built : force_pieces (module_code_allocated md) = Some os.
Let sy := Abi.module_symbols md.

(** The compiler emits a body even for setjmp. Its missing driver
    entry records a gap in selection, not a failed allocation. *)
Theorem function_at i f : nth_error md i = Some (IFunc f) ->
  exists pl rc code, Abi.lower_function sy f = Some pl /\ allocated_context sy f pl = Some rc /\
    function_code_allocated sy f pl = Some code /\ nth_error os i = Some [code] /\
    aligned_function f pl /\
    nth_error (pieces md) i = Some (if setjmp_func f then None else Some (function_items i f pl rc)).
Proof.
  intro At. destruct (emitted_function_piece _ _ _ _ Built At) as (pl & code & Lower & Emit & Piece).
  destruct (allocated_body_at _ _ _ _ Emit) as (rc & tail & Context & _ & _).
  exists pl,rc,code. split; [exact Lower|]. split; [exact Context|]. split; [exact Emit|].
  split; [exact Piece|]. split; [exact (lower_aligned _ _ _ Lower)|].
  rewrite (slot _ _ _ At). cbn [items_of]. now rewrite Lower,Context.
Qed.

(** Membership refers to the exact plan at this index. In particular,
    a second function with the same body cannot supply its evidence. *)
Theorem enumerated x : In x (items md) <-> exists i f pl rc code a,
  nth_error md i = Some (IFunc f) /\ setjmp_func f = false /\
  Abi.lower_function sy f = Some pl /\ allocated_context sy f pl = Some rc /\
  function_code_allocated sy f pl = Some code /\ nth_error os i = Some [code] /\
  x = Item i f pl rc a /\ required f pl a.
Proof.
  rewrite item_origin. split.
  - intros (i & f & pl & rc & At & Plain & Lower & Context & Here).
    destruct (function_at i f At) as (p & r & code & P & R & Emit & Piece & _).
    unfold sy in *. rewrite Lower in P. injection P as <-. rewrite Context in R. injection R as <-.
    apply actions in Here as (a & Eq & Need). exists i,f,pl,rc,code,a. repeat split; assumption.
  - intros (i & f & pl & rc & code & a & At & Plain & Lower & Context & _ & _ & Eq & Need).
    exists i,f,pl,rc. split; [exact At|]. split; [exact Plain|]. split; [exact Lower|].
    split; [exact Context|]. apply actions. exists a. now split.
Qed.

(** A missing slot has only one possible cause once the emitter
    has returned every piece. Data and aliases contribute empty lists. *)
Theorem missing : In None (pieces md) <-> exists i f,
  nth_error md i = Some (IFunc f) /\ setjmp_func f = true.
Proof.
  split.
  - intro H. apply numbered_in in H as (i & it & At & [Eq|[]]).
    destruct it as [f| | |]; try discriminate. exists i,f. split; [exact At|].
    destruct (function_at i f At) as (pl & rc & code & _ & _ & _ & _ & _ & Slot).
    rewrite (slot _ _ _ At) in Slot. cbn [Nat.add] in Eq. rewrite Eq in Slot.
    destruct (setjmp_func f); [reflexivity|discriminate].
  - intros (i & f & At & Jump). destruct (function_at i f At) as (pl & rc & code & _ & _ & _ & _ & _ & Slot).
    rewrite Jump in Slot. exact (nth_error_In _ _ Slot).
Qed.

Local Lemma failed {A} (test : A -> bool) xs : forallb test xs = false ->
  exists x, In x xs /\ test x = false.
Proof.
  induction xs as [|x xs IH]; [discriminate|]. cbn [forallb].
  destruct (test x) eqn:Test.
  - intro H. destruct (IH H) as (y & Member & Bad). exists y. split; [now right|exact Bad].
  - intro H. exists x. split; [now left|exact Test].
Qed.

(** The witness names the emitted code even when setjmp prevented
    selection from inspecting it. Otherwise it identifies a particular
    entry, label, instruction or terminator for which the rule failed. *)
Theorem refusal family : all_in_family family md = false <->
  exists i f pl rc code, nth_error md i = Some (IFunc f) /\
    Abi.lower_function sy f = Some pl /\ allocated_context sy f pl = Some rc /\
    function_code_allocated sy f pl = Some code /\ nth_error os i = Some [code] /\
    (setjmp_func f = true \/ (setjmp_func f = false /\
      exists a, required f pl a /\ family md (Item i f pl rc a) = false)).
Proof.
  split.
  - unfold all_in_family. intro H. apply failed in H as ([xs|] & Member & Bad).
    + apply failed in Bad as (x & Here & Reject).
      assert (InList : In x (items md)).
      { apply in_flat_map. exists (Some xs). now split. }
      apply enumerated in InList as (i & f & pl & rc & code & a & At & Plain & Lower & Context & Emit & Piece & -> & Need).
      exists i,f,pl,rc,code. repeat split; try assumption. right. split; [exact Plain|]. exists a. now split.
    + apply missing in Member as (i & f & At & Jump).
      destruct (function_at i f At) as (pl & rc & code & Lower & Context & Emit & Piece & _).
      exists i,f,pl,rc,code. repeat split; try assumption. now left.
  - intros (i & f & pl & rc & code & At & Lower & Context & Emit & Piece & Reason).
    apply not_true_is_false. intro All. destruct Reason as [Jump|[Plain (a & Need & Reject)]].
    + assert (Miss : In None (pieces md)) by (apply missing; exists i,f; now split).
      exact (diff_false_true (proj1 (forallb_forall _ _) All _ Miss)).
    + assert (Here : In (Item i f pl rc a) (items md)).
      { apply enumerated. exists i,f,pl,rc,code,a. repeat split; assumption. }
      rewrite (checked family md _ All Here) in Reject. discriminate.
Qed.
End File.
