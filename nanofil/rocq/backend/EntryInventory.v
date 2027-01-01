(** When the caller uses the packet adapter, it lends no stack arguments.
    The loader's inventory and the caller's preservation facts then give
    the adapter all its facts about symbols and tables. *)
From Stdlib Require Import List ZArith Bool.
From Nanofil Require Import Syntax.
From Backend Require Import Amd64Machine SelectTerms SelectRep SelectRuntime SelectCrossEdge.
From Backend Require SelectRetained SelectContext BufferEntry BufferBody DirectInventory FixedActivation.
Local Open Scope Z_scope.

Record image w A c : Prop := {
  member : In (IFunc (call_function c)) (program A);
  fixed : variadic_func (call_function c) = false;
  label : BufferEntry.label (call_function c) = Some (call_label c);
  target : FixedActivation.target w A c;
  start : represents_memory w (call_machine c) (call_memory c);
  free : lock_state w (bytes (call_machine c)) (tls (call_machine c)) = released;
  inventory_ok : DirectInventory.check w (program A) (call_machine c) = true;
  empty : registered_frame w = empty_frame
}.

Theorem at_packet w md c :
  DirectInventory.check w md (call_machine c) = true ->
  BufferEntry.label (call_function c) = Some (call_label c) ->
  SelectRetained.preservation w md c ->
  SelectContext.static_link w md (call_machine c) (limit (call_machine c)) /\
  origin_tables w md (call_machine c) /\
  (forall n b x, function_lower w n = Some b -> function_bytes w n b x -> ~ BufferEntry.loan c x) /\
  BufferBody.tables w md c.
Proof.
  intros Checked Label Prior.
  pose proof (SelectRetained.entry_origins _ _ _ Prior) as Origins.
  assert (Link : SelectContext.static_link w md (call_machine c) (limit (call_machine c))).
  { apply (DirectInventory.static w md c c Checked).
    - split; [reflexivity|intros x X; split; reflexivity].
    - exact (proj1 (proj2 Origins)). }
  refine (conj Link (conj Origins (conj _ _))).
  - intros n b x Pin X. rewrite (BufferEntry.buffer_loan c Label).
    assert (M : metadata w x) by (right; right; left; now exists n,b).
    exact (proj2 (proj2 (proj2 Origins) x M)).
  - split.
    + intros n lk a items linkage flags Item Flags.
      destruct (SelectContext.definitions _ _ _ _ Link _ _ _ _ _ _ Item Flags) as [g Row].
      exists g. split; [exact Row|exact (DirectInventory.own w md c Checked _ _ _ _ Item)].
    + intros n g flag Row x Range. rewrite (BufferEntry.buffer_loan c Label).
      split; exact (SelectRetained.entry_cache _ _ _ Prior n g flag Row x Range).
Qed.
