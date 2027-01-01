(** An adapter can copy a function address without calling the function.
    The inventory identifies the function by its imported name and its
    [[lower]]. For a data address the caller also supplies a live region. *)
From Stdlib Require Import Bool.
From Stdlib Require Fin.
From Backend Require Import SelectTerms SelectRuntime SelectCrossEdge ImageViews.
From Backend Require DirectInventory ImageExtended ImageGlobals.

Theorem imported_value {count} (files : Fin.t count -> file) (V : @views count) first i D c :
  let md := program (files i) in
  DirectInventory.check (at_file V i) md (call_machine first) = true ->
  ImageExtended.globals files V (call_memory c) ->
  value_imports (active_world V i D) md c.
Proof.
  intros md Test Globals n Value.
  destruct (ImageGlobals.foreign_fn (at_file V i) n) eqn:Fn.
  - right. exact (ImageGlobals.foreign_ok _ _ Fn).
  - left. pose proof Value as (CopyOp & _ & Direct & Alias & Data & _).
    pose proof (DirectInventory.copied _ _ first Test n CopyOp) as Row.
    cbn [DirectInventory.op_ok] in Row. rewrite Direct,Alias,Data,Fn in Row.
    destruct (imported_data (at_file V i) n) as [[g flag]|] eqn:Cache; [|discriminate].
    destruct (Globals i n g flag Value Fn Cache) as (obj & LiveData).
    exists g,flag,obj. exact (conj Cache LiveData).
Qed.
