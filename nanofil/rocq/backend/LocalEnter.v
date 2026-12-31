(** Calls and block entries introduce fresh bindings. We check the
    argument packet and the incoming phi operands before making those
    bindings available to the next instruction. *)
From Stdlib Require Import List ZArith Bool Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Machine Validate Cfg Identity ExternalCalls ExternalMachine Steps Dominance Sites Walk Invariant Evidence Single.
From Backend Require Import LocatedAllocation LocatedSharedCaps LocatedLive LocatedCuts OpenIR LinkedIR LocatedMemory LocatedResult LocatedBindings InitialCaps SelectTerms SelectCrossEdge LocalNested LocalPush LocalPath. Require Backend.LinkedExact.
From Backend Require LinkedRows InitialStep SelectLocalFrame SelectRetained Marked BufferedOrigin SelectTyped.
Import ListNotations.
From Backend Require Import SelectLocalFrame.
Local Open Scope Z_scope.
From Backend Require Import LocalWrite.
(** A call inside this file binds only words that exclude the older object. *)
Lemma enter base reg ge fr m i g packet pd callee : valid (ge_module ge) = Some true ->
  In (IFunc (fr_fn fr)) (ge_module ge) -> Marked.safe_env LocalNested.clear (fr_fn fr) m (fr_env fr) -> Marked.passable i ->
  valid_inst (ge_module ge) (temp_defs (fr_fn fr)) i = true -> inst_step ge fr m i = Some (ICall g packet pd) ->
  packet_frame g packet = Some callee -> object_region base (m_regions m) = Some reg -> r_kind reg = Stack -> avoids base (fr_env callee).
Proof.
  intros V Member Env P U E Frame At K.
  destruct (proj2 (inst_step_call_shape _ _ _ _ _ _ _ E)) as [(r & v & args & ->)|(r & v & args & ->)].
  - destruct v as [| |s]; try discriminate E. apply andb_true_iff in U as [_ Values]. cbn [inst_step] in E.
    destruct (map_option _ _) as [xs|] eqn:X; [|discriminate].
    destruct (find_fn _ _) as [[gf|n]|] eqn:F; [|discriminate|unfold external_call in E; cases E; discriminate].
    injection E as -> <- <-. eapply packet_away; [exact At|exact K| |exact Frame]. exact (Marked.clean_args _ _ _ _ _ _ _ _ V Member Env P Values X).
  - apply andb_true_iff in U as [_ Values]. unfold inst_step,indirect_free,free_return in E. cases E. injection E as -> <- <-.
    match goal with H : map_option _ _ = Some _ |- _ => pose proof (Marked.clean_args _ _ _ _ _ _ _ _ V Member Env P Values H) as Good end.
    match goal with R : indirect_call_conv _ _ _ _ = Some _ |- _ => rename R into Conv end.
    unfold indirect_call_conv in Conv. destruct (Nat.ltb _ _); [discriminate|].
    destruct (map2_option _ _ _) eqn:Map; [|discriminate]. injection Conv as <- <-.
    eapply packet_away; [exact At|exact K| |exact Frame]. eapply Marked.clean_map; [|apply Marked.clean_first; exact Good|exact Map].
    intros a x' y H H0. exact (Marked.clean_generic _ _ (fst a) (snd a) _ _ H H0).
Qed.
(** Phi assignments read the old environment before installing the new bindings. *)
Lemma phi ge b m e ps from v : avoids b e -> sources_ok ge [] m ->
  (exists r, object_region b (m_regions m) = Some r /\ r_kind r = Stack) ->
  phis_env ge ps from e = Some v -> avoids b v.
Proof.
  intros Env S At. unfold phis_env. destruct from as [p|]; [|destruct ps; [now intros [= <-]|discriminate]].
  match goal with |- fold_left ?step _ _ = _ -> _ =>
    enough (Fold : forall acc, avoids b acc -> fold_left step ps (Some acc) = Some v -> avoids b v) by exact (Fold e Env) end.
  induction ps as [|[d k pairs] ps IH]; intros acc E H.
  { injection H as <-. exact E. }
  cbn [fold_left] in H. destruct (lookup p pairs) as [w|] eqn:X; [|rewrite phis_fold_none in H; discriminate].
  destruct (value_x _ _ _ _) as [x|] eqn:Y; [|rewrite phis_fold_none in H; discriminate].
  eapply IH; [|exact H]. apply put_away; [exact E|exact (read_away _ _ _ _ _ _ _ Env S At Y)].
Qed.
(** If a deferred failure changes the continuation, the replacement leaves memory alone. *)
Lemma deferred b ge fr m i out od e ls t : doomed_result ge fr m i out = Some od ->
  avoids b (fr_env fr) -> sources_ok ge [] m -> (exists r, object_region b (m_regions m) = Some r /\ r_kind r = Stack) -> fst od = IContinue e ls t -> out = IContinue e ls t \/
  avoids b e /\ t = m.
Proof.
  intros H Env S At E. destruct (ahead_inst i) eqn:Ahead.
  - destruct i; try discriminate. destruct k; try discriminate. destruct o; try discriminate.
    destruct args as [|v [|w args]]; try discriminate.
    unfold doomed_result in H. destruct out; try (injection H as <-; now left).
    destruct o; try (injection H as <-; now left).
    + destruct why; try (injection H as <-; now left).
      destruct (value_x _ _ _ _) as [x|] eqn:X; [|discriminate]. injection H as <-. injection E as <- _ <-.
      right. split; [apply put_away; [exact Env|exact (read_away _ _ _ _ _ _ _ Env S At X)]|reflexivity].
    + destruct (fr_doomed fr), why; injection H as <-; discriminate.
  - rewrite (doomed_result_other _ _ _ _ _ Ahead) in H. destruct out; try (injection H as <-; now left).
    destruct o; try (injection H as <-; now left). destruct (fr_doomed fr), why; injection H as <-; discriminate.
Qed.
