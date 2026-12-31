(** A file that calls only known functions never needs the image's
    registry. We replay each copy of a function pointer at the check
    that consumes it. The [[validator]] then carries that result to
    the raw call, even across steps that allocate or free memory. *)
From Stdlib Require Import List Bool Relations ZArith.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Ops Runtime Semantics Machine Validate Dominance Sites Evidence Walk Steps Identity Invariant Single Chain Renew Persistence Doomed ExternalCalls ExternalMachine.
From Backend Require Import OpenIR OpenReplay OpenLocated SelectImport ImageEnvironment.
From Backend Require SelectFastSource ImageRegistry LocatedAllocation LocatedSharedCaps.
Import ListNotations.
Local Open Scope Z_scope.

Section Fixed.
Variable md : Syntax.module.
Variable gs : list (name * ptr).
Variable free : word -> Memory.mem -> option (res unit * Memory.mem).
(** An empty registry lets us recover a visible function binding from
    any successful check. We compare both machines with this one. *)
Let strict := mkEnvironment md gs free (Some (fun _ => None)) [].
Hypothesis Names : forall s a n, lookup s gs = Some (mkPtr a (Fn n)) -> s = n.
Hypothesis Named : forall s a b, lookup s gs <> Some (mkPtr a (OpaqueFn b)).
Hypothesis Valid : checked_module md.
Hypothesis Fixed : needs_dynamic md = false.

Lemma operand c l q v rest j a cap : justified strict md c -> fr_doomed (c_frame c) = None ->
  fr_at (c_frame c) = Exec l (Let q F CheckFunction [v] :: rest) j ->
  value_x strict (fr_env (c_frame c)) P v = Some (WPtr (mkPtr a cap)) ->
  (match cap with Fn _ | OpaqueFn _ => True | _ => False end) ->
  exists s, lookup s gs = Some (mkPtr a cap).
Proof.
  intros [[[Shape [Bad|Scope]] _] _] Good At Val Kind; [contradiction|].
  assert (Global : forall s, value_x strict (fr_env (c_frame c)) P (Global s) = Some (WPtr (mkPtr a cap)) ->
      exists t, lookup t gs = Some (mkPtr a cap)).
  { intros s Found. exists s. cbn [value_x strict ge_globals] in Found. destruct (lookup s gs) eqn:L.
    - injection Found as ->. reflexivity.
    - destruct cap; try contradiction; discriminate. }
  destruct v as [p|z|s]; [|destruct cap; try contradiction; discriminate|now apply (Global s)].
  unfold shaped in Shape. cbv zeta in Shape. rewrite At in Shape.
  destruct Shape as (M & Reach & b & k & B & Bound & Suffix & Jump).
  destruct (skipn_cons _ _ _ _ _ (eq_sym Suffix)) as (Nth & _).
  destruct (SelectFastSource.copied_function (fr_fn (c_frame c)) p) as [s|] eqn:Copy.
  2: { pose proof (dynamic_site _ _ _ _ _ M (proj1 (find_block_in _ _ _ B)) (nth_error_In _ _ Nth) Copy). congruence. }
  pose proof (SelectFastSource.copied_function_spec _ _ _ Copy) as Def.
  pose proof (point_site_exec _ _ _ _ j B Bound) as Point. rewrite <- Suffix, <- At in Point.
  pose proof (operand_at md (c_frame c) _ _ Valid M Reach Point b k _ p B Nth eq_refl
    (or_introl eq_refl) ltac:(unfold once_has; now rewrite Def)) as Dom.
  destruct (dominating_replays _ _ _ _ _ _ _ Scope Point Def eq_refl Dom)
    as (old & mem & out & locals & after & Step & Result & _).
  apply (Global s). cbn [inst_step op_arg_classes map2_option value_x] in Step.
  cbn [value_x] in Val. rewrite <- Result in Val. cbn [value_x].
  destruct (lookup s (ge_globals strict)); injection Step as <- _ _; rewrite lookup_put_same in Val; exact Val.
Qed.

(** The raw call reads the checked temporary. Its evidence in the
    replay therefore identifies the same visible pointer. *)
Lemma raw c l r v args rest j : justified strict md c -> fr_doomed (c_frame c) = None ->
  fr_at (c_frame c) = Exec l (RawCall r v args :: rest) j ->
  exists a n, value_x strict (fr_env (c_frame c)) F v = Some (WPtr (mkPtr a (Fn n))) /\
    lookup n gs = Some (mkPtr a (Fn n)).
Proof.
  intros (_ & [[_ [_ [Bad|Point]]] _] & _) Good At; [contradiction|].
  destruct (InterpPersistence.I.point_ok_exec_inv _ _ _ _ _ _ _ Point At)
    as (E & b & out & k & _ & _ & _ & _ & _ & [(live & Walk & _)|(access & tail & live & Eq & _ & _ & Pair)]).
  { destruct (walks_cons _ _ _ _ _ Walk) as (xs & ys & Step & _). rewrite raw_call_alone in Step. discriminate. }
  injection Eq as <- _. destruct Pair as [(fb & pre & [Cover|Touch] & _)|(_ & d & p & actual & [a cap] & Call & Look & Check)]; try discriminate.
  injection Call as _ -> _. destruct cap as [| | |n| | |base]; try discriminate.
  2: { unfold function_check_res in Check. cbn [strict ge_opaque existsb ptr_cap ptr_addr] in Check.
    rewrite andb_false_r in Check. discriminate. }
  unfold function_check_res,function_pointer in Check. cbn [ptr_cap ptr_addr strict ge_registry ge_globals] in Check.
  destruct (lookup n gs) as [[x cap]|] eqn:L; [|discriminate]. destruct cap as [| | |m| | | ]; try discriminate.
  pose proof (Names _ _ _ L) as ->. cbn [ptr_addr] in Check. destruct (Z.eqb_spec x a); [subst|discriminate].
  cbn [fst] in Look. exists a,m. split; [cbn [value_x]; now rewrite Look|exact L].
Qed.

Variable reg : option (name -> option Z).
Variable opaque : list Z.
Let ge := mkEnvironment md gs free reg opaque.
Lemma checked a n : lookup n gs = Some (mkPtr a (Fn n)) ->
  function_check_res ge (mkPtr a (Fn n)) = Some ok.
Proof.
  intro Look. unfold function_check_res. cbn [ptr_cap]. rewrite (visible_function ge _ _ Look eq_refl).
  cbn [ptr_addr]. now rewrite Z.eqb_refl.
Qed.
Lemma same_step c : justified strict md c -> step ge c = step strict c.
Proof.
  intro J. unfold step. destruct (fr_at (c_frame c)) as [| |l [|i rest] j] eqn:At; try reflexivity.
  destruct i as [d k o args| | | | |r v args| | | | |]; try reflexivity.
  - destruct k; try reflexivity. destruct o; try reflexivity. destruct args as [|v [|z vs]]; try reflexivity.
    destruct (fr_doomed (c_frame c)) eqn:D; [reflexivity|].
    cbn [inst_step]. change (value_x ge) with (value_x strict).
    destruct (value_x strict _ P v) as [[|[a cap]|]|] eqn:Val; try reflexivity.
    destruct cap as [| | |n| | |b]; try reflexivity.
    2: { destruct (operand _ _ _ _ _ _ _ _ J D At Val I) as [s L]. exact (False_rect _ (Named s a b L)). }
    destruct (operand _ _ _ _ _ _ _ _ J D At Val I) as [s L]. rewrite (Names _ _ _ L) in L.
    rewrite (checked a n L). unfold function_check_res. cbn [ptr_cap].
    rewrite (visible_function strict _ _ L eq_refl). cbn [ptr_addr]. now rewrite Z.eqb_refl.
  - destruct (fr_doomed (c_frame c)) eqn:D; [reflexivity|].
    destruct (raw _ _ _ _ _ _ _ J D At) as (a & n & V & L).
    cbn [inst_step]. change (value_x ge) with (value_x strict). rewrite V.
    rewrite (checked a n L). unfold function_check_res. cbn [ptr_cap].
    rewrite (visible_function strict _ _ L eq_refl). cbn [ptr_addr]. now rewrite Z.eqb_refl.
Qed.

Lemma same_site c s : justified strict md c -> open_site ge c s -> open_site strict c s.
Proof.
  intros J [Direct|(Good & q & b & At & V & _ & _ & Find & NF)]; [now left|].
  destruct (raw _ _ _ _ _ _ _ J Good At) as (a & n & Val & L).
  change (value_x ge) with (value_x strict) in V. rewrite V in Val. injection Val as <- <-.
  right. split; [exact Good|]. exists q,b. split; [exact At|]. split; [exact V|].
  split; [exact (visible_function strict _ _ L eq_refl)|]. split; [|now split].
  unfold function_check_res. cbn [ptr_cap]. rewrite (visible_function strict _ _ L eq_refl).
  cbn [ptr_addr]. now rewrite Z.eqb_refl.
Qed.

(** We keep the answers of external calls fixed. As in the open
    soundness proof, each transition must preserve object identities
    and keep the resulting regions in bounds. *)
Definition path (E : OpenIR.effect) := clos_refl_trans config (fun c d =>
  open_step E ge c d /\ persists (c_mem c) (c_mem d) /\ objects_fit (m_regions (c_mem d))).
Lemma along E c d : path E c d -> objects_fit (m_regions (c_mem c)) -> justified strict md c ->
  objects_fit (m_regions (c_mem d)) /\ justified strict md d.
Proof.
  intro Run. induction Run; [|auto|intros Fit J; destruct (IHRun1 Fit J); auto].
  intros Fit J. destruct H as [S [Keep After]]. split; [exact After|].
  refine (justified_step (fun _ => E ge) strict md x y Valid eq_refl _ Keep Fit After J).
  destruct S as [c d CoreStep|c s xs o m e Site Args Eff Bind].
  - apply open_core. destruct CoreStep as [c d Next|c q k b Alloc Fresh].
    + apply step_next. now rewrite <- (same_step c J).
    + eapply step_fresh; [rewrite <- (same_step c J); exact Alloc|exact Fresh].
  - eapply open_return; [exact (same_site _ _ J Site)|exact Args|exact Eff|exact Bind].
Qed.
End Fixed.

(** An indirect call can convert its fixed arguments and keep a
    different packet for the variadic arguments. Neither choice changes
    the evidence at function entry. *)
Lemma entry ge md f args fr m fuel : checked_module md -> In (IFunc f) md ->
  packet_frame f args = Some fr -> justified ge md (mkConfig fr [] m fuel).
Proof.
  intros V M Frame. destruct (call_frame_entry _ _ _ Frame) as (Name & Good & l & E & At).
  split.
  - rewrite <- Name in M,E. destruct (at_entry ge md fr m l V M E At) as [Shape Scope].
    split; [split; [exact Shape|now right]|constructor].
  - split.
    + split; [exact (InterpPersistence.I.call_frame_ok _ _ _ _ _ _ V M Frame)|constructor].
    + intro Bad. contradiction Bad.
Qed.

(** The image and the original file interpreter agree at every stop
    along a valid execution. The execution can start on either machine.
    A module without checked instructions needs only the history of
    its current block to rule out both kinds of function check. *)
Theorem agreement T i md f xs fr m fuel c reg opaque E : valid md = Some true ->
  LocatedAllocation.plain_module md -> needs_dynamic md = false ->
  In (IFunc f) md -> packet_frame f xs = Some fr -> objects_fit (m_regions m) ->
  path md (globals T i) free_res reg opaque E (mkConfig fr [] m fuel) c ->
  step (image_env T i md) c = step (mkGenv md (globals T i) free_res) c.
Proof.
  intros V Plain Fixed Member Frame Fit Run.
  destruct (module_checked md) eqn:Stage.
  - assert (Names : forall s a n, lookup s (globals T i) = Some (mkPtr a (Fn n)) -> s = n)
      by (intros s a n L; exact (proj1 (ImageRegistry.visible_row _ _ _ _ _ L))).
    assert (Named : forall s a b, lookup s (globals T i) <> Some (mkPtr a (OpaqueFn b))).
    { intros s a b L. destruct (lookup_some_in _ _ _ _ L) as (k & _ & Here).
      apply in_map_iff in Here as (r & Eq & _). unfold pointer in Eq.
      destruct (value r) as [g ro|]; [destruct ro|]; discriminate. }
    assert (Valid : checked_module md) by now split.
    pose proof (proj2 (along _ _ _ Names Named Valid Fixed _ _ _ _ _ Run Fit
      (entry _ _ _ _ _ _ _ Valid Member Frame))) as J.
    exact (eq_trans (same_step _ _ _ Names Named Valid Fixed (Some (lower T)) (opaque_rows T) c J)
      (eq_sym (same_step _ _ _ Names Named Valid Fixed None [] c J))).
  - assert (Start : LocatedSharedCaps.tracked md (mkConfig fr [] m fuel))
      by (split; [constructor|exact (LocatedSharedCaps.entry_history _ _ _ _ V Plain Member Frame)]).
    assert (Track : LocatedSharedCaps.tracked md c).
    { induction Run; [|assumption|auto].
      exact (open_track E md (mkEnvironment md (globals T i) free_res reg opaque) _ _ V Plain eq_refl (proj1 H) Start). }
    destruct Track as (_ & M & D & Ready & _).
    unfold step. destruct (fr_at (c_frame c)) as [| |l [|ins rest] j]; try reflexivity.
    inversion Ready as [| |b k code B R Pos Bound Scope]; subst.
    assert (No : checked_inst ins = false).
    { destruct (checked_inst ins) eqn:Check; [|reflexivity]. exfalso. apply Bool.diff_true_false.
      rewrite <- Stage. symmetry. unfold module_checked. apply existsb_exists.
      exists (IFunc (fr_fn (c_frame c))). split; [exact M|]. apply existsb_exists.
      exists b. split; [exact (proj1 (find_block_in _ _ _ B))|]. apply orb_true_iff. left.
      apply existsb_exists. exists ins. split; [|exact Check].
      exact (nth_error_In _ _ (proj1 (skipn_cons _ _ _ _ _ Pos))). }
    destruct ins as [d k' o args| | | | | | | | | |]; try reflexivity; try discriminate.
    destruct o; try reflexivity; discriminate.
Qed.
