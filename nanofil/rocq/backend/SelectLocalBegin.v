(** The first instruction that names a local consumes part of the
    caller's reservation. The IR records a [[fresh]] base in the
    [[frame]] and leaves every temporary where it was. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics.
From Backend Require Import Located LocatedAllocation SelectCopy SelectLocalSpace.
Import ListNotations.
Local Open Scope Z_scope.

Lemma begin_local ge lo f st locals cs b rest j m fuel x n base hi later :
  let next := allocated m (local_req n) base in
  lookup x locals = Some None -> 0 <= n -> room (base,hi) m (budget ((x,n)::later)) ->
  lstep ge lo (at_inst f st locals cs b (LocalAlloc x n :: rest) j m fuel)
    (at_inst f st (put x (Some (new_id m base)) locals) cs b rest j next fuel) /\
  fresh m (local_req n) base /\ base+n <= 2^48 /\ room (base + stride n,hi) next (budget later).
Proof.
  intros next Pending Size Room. destruct (take_local _ _ _ _ _ _ Room Size) as [Fresh Remaining].
  split.
  - set (result := fun a => mkConfig (Semantics.mkFrame f (view (lo_place lo f) st)
      (put x (Some (new_id m a)) locals) None (Exec b rest j)) (callers_of lo cs) (allocated m (local_req n) a) fuel).
    eapply lstep_local with (s0:=st) (s1:=st) (s2:=st) (c':=result base);
      try apply loses_same; try apply writes_same; try reflexivity.
    apply (step_fresh ge _ (local_req n) result base); [|exact Fresh].
    cbn [Semantics.step config_of with_store c_frame frame_of fr_at fr_doomed c_mem lc_frame lc_mem lf_at lf_doomed
      inst_step lf_fn lf_store fr_env fr_locals lf_locals]. now rewrite Pending.
  - split; [exact Fresh|]. split; [|exact Remaining].
    destruct Room as (_ & _ & Bound & Fit & _). cbn [budget] in Bound.
    pose proof (stride_spec n). pose proof (budget_nonnegative later). lia.
Qed.
