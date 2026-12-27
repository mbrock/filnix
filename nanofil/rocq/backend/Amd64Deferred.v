(** A scheduled [[check_ahead|check]] can reject a span even when
    its first access fits. The IR records a deferred [[trap]] and
    continues. We prove that a later raw access forces that trap
    when its last byte reaches the end of the rejected span.

    We consider a straight line in one block. Each intervening
    instruction must be [[ahead-transparent]] and its ordinary
    instruction evaluator must continue. This allows loads and
    stores that change the data. The proof derives preservation
    of the region table and runs the prefix in the doomed frame. *)

From Stdlib Require Import ZArith List Bool Lia Relations.Relation_Operators.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics Machine.
From Nanofil Require Ops Validate Runtime Doomed Identity.
From Backend Require Import Amd64Machine Amd64Checks Amd64Access Amd64IR Amd64ReusedCheck.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Running the prefix

    The instruction evaluator reads the temporary environment
    and local variables. The surrounding step handles the saved
    trap reason and advances the program counter. *)

Definition prefix_frame cfg e :=
  let fr := c_frame cfg in
  mkFrame (fr_fn fr) e (fr_locals fr) None (fr_at fr).

Fixpoint transparent_run ge cfg e m code :=
  match code with
  | [] => Some (e,m)
  | i :: rest =>
      if ahead_transparent i then
        match inst_step ge (prefix_frame cfg e) m i with
        | Some (IContinue e' _ m') => transparent_run ge cfg e' m' rest
        | _ => None
        end
      else None
  end.

Local Lemma continuing_preserves ge fr m i e' locals m' :
  ahead_transparent i = true ->
  inst_step ge fr m i = Some (IContinue e' locals m') ->
  locals = fr_locals fr /\ m_regions m' = m_regions m.
Proof.
  intros T H. destruct i; try discriminate T.
  1: destruct (special_let o) eqn:S;
       [destruct o; try discriminate S; destruct k; discriminate T
       |rewrite (inst_step_let _ _ _ _ _ _ _ S) in H].
  all: unfold inst_step, bind_res, store_out in H; cases H; inversion H; subst;
    split; try reflexivity.
  - eapply Identity.op_res_regions. eassumption.
  - eapply Identity.store_res_regions. eassumption.
Qed.

Local Lemma continue_doomed ge fr m i e locals m' :
  doomed_result ge fr m i (IContinue e locals m') =
    Some (IContinue e locals m',fr_doomed fr).
Proof.
  destruct i; try reflexivity. destruct k, o; try reflexivity.
  destruct args as [|v [|v' vs]]; reflexivity.
Qed.

Lemma run_doomed_prefix ge cfg b j e m code tail e' m' why :
  transparent_run ge cfg e m code = Some (e',m') ->
  reachable ge (deferred_code cfg b (code ++ tail) j e m why)
               (deferred_code cfg b tail j e' m' why) /\
  m_regions m' = m_regions m.
Proof.
  induction code as [|i rest IH] in e, m |- *.
  - cbn [transparent_run]. intro H. injection H as <- <-. split; [apply rt_refl|reflexivity].
  - cbn [transparent_run]. destruct (ahead_transparent i) eqn:T; [|discriminate].
    destruct (inst_step ge (prefix_frame cfg e) m i) as [[e1 locals m1| | | | ]|] eqn:H;
      try discriminate.
    destruct (continuing_preserves _ _ _ _ _ _ _ T H) as [-> Same].
    intro Run. destruct (IH e1 m1 Run) as [Steps Regions]. split; [|congruence].
    eapply rt_trans; [|exact Steps]. apply rt_step, step_next.
    cbn [step app deferred_code fr_at fr_doomed c_frame c_mem]. rewrite T.
    change (inst_step ge (mkFrame (fr_fn (c_frame cfg)) e (fr_locals (c_frame cfg))
                (Some why) (Exec b (i :: rest ++ tail) j)) m i =
              Some (IContinue e1 (fr_locals (c_frame cfg)) m1)) in H.
    rewrite H. cbn beta iota zeta. rewrite continue_doomed. reflexivity.
Qed.

(** ## Reaching the failing byte

    The last access can load a scalar or a pointer, or store a
    scalar. A store needs a value of the right class. A pointer
    load must use a protocol that the IR permits in a doomed frame. *)

Inductive forcing_access ge e q off : inst -> Validate.access_type -> Prop :=
| ForceLoad d k t :
    forcing_access ge e q off (Let d k (RawLoad t off) [Tmp q]) (Validate.XLoad t)
| ForcePointer d es :
    ahead_transparent (Let d P (RawLoadPointer off es) [Tmp q]) = true ->
    forcing_access ge e q off (Let d P (RawLoadPointer off es) [Tmp q]) Validate.XPtr
| ForceStore w v k n :
    w <> Wp -> width_value_class w = Some k -> value_x ge e k v = Some (WInt n) ->
    forcing_access ge e q off (RawStore w off v (Tmp q)) (Validate.XWidth w).

(** The access fault becomes the saved trap even when the final
    access has different rights or alignment from the early check. *)
Local Lemma force_fault ge cfg b j e m i tail q pp off x why :
  lookup q e = Some (WPtr pp) -> forcing_access ge e q off i x ->
  (forall r al, exists w,
    access_res m (raw_address (ptr_addr pp) off) (ptr_cap pp)
      (fst (Validate.access_size_align x)) r al = Some (RTrap w)) ->
  final ge (deferred_code cfg b (i :: tail) j e m why) (Trap (Early why)).
Proof.
  intros Lookup Kind Fail.
  assert (T : ahead_transparent i = true).
  { destruct Kind; [destruct k; reflexivity|assumption|
                    destruct w; try reflexivity; contradiction]. }
  set (fr := c_frame (deferred_code cfg b (i :: tail) j e m why)).
  assert (Stop : exists w, inst_step ge fr m i = Some (IStop (Unchecked w)) /\
                             w <> Alias /\ w <> WhyLimit).
  { destruct Kind as [d k t|d es Allowed|w v k n Nonptr K V].
    - destruct (Fail Read 1) as [reason H]. exists reason.
      split; [|exact (Doomed.access_res_reason _ _ _ _ _ _ _ H)].
      unfold fr. rewrite inst_step_let by reflexivity.
      cbn [op_arg_classes map2_option value_x c_frame fr_env deferred_code].
      rewrite Lookup. cbn [word_at_class Ops.op_res Ops.op_res_int]. unfold Ops.int_load_res.
      destruct t; cbn [Validate.access_size_align fst] in H; now rewrite H.
    - destruct (Fail Read 8) as [reason H]. exists reason.
      split; [|exact (Doomed.access_res_reason _ _ _ _ _ _ _ H)].
      unfold fr. cbn [inst_step op_arg_classes map2_option value_x c_frame fr_env deferred_code].
      rewrite Lookup. cbn [word_at_class Ops.op_res Ops.op_res_int].
      cbn [Validate.access_size_align fst] in H. now rewrite H.
    - destruct (Fail Write (match w with Wx => 8 | _ => 1 end)) as [reason H]. exists reason.
      split; [|exact (Doomed.access_res_reason _ _ _ _ _ _ _ H)].
      unfold fr. cbn [inst_step c_frame fr_env deferred_code]. rewrite K, V.
      cbn [value_x]. rewrite Lookup. cbn [word_at_class].
      destruct w; try contradiction; cbn [Validate.access_size_align fst width_bytes] in H;
        cbn [Ops.store_res width_bytes]; now rewrite H. }
  destruct Stop as [w [Fault [A L]]].
  unfold final. cbn [step c_frame deferred_code fr_at fr_doomed c_mem]. rewrite T.
  unfold fr in Fault. cbn [c_frame deferred_code] in Fault. rewrite Fault.
  destruct w; try contradiction; destruct Kind; try reflexivity; destruct k; reflexivity.
Qed.

(** The first byte is in the object, but the object ends before
    the end of the wider range. This is the memory condition in
    the IR proof of the [[doomed frame]] invariant. *)
Local Lemma short_object m a c n rights al own :
  raw_address a 0 = a -> 0 < own < n -> Runtime.objects_fit (m_regions m) ->
  access_res m a c own rights al = Some ok ->
  access_res m a c n rights al = Some (RTrap OutOfBounds) ->
  Doomed.doom_mem m (mkPtr a c) 0 n.
Proof.
  intros W N Fit Own Whole.
  destruct (Doomed.doom_from_checks _ _ _ _ _ _ _ _ _ Own ltac:(discriminate) Whole)
    as [base [r [Cap [Region [Below [First End]]]]]].
  destruct (Fit _ _ Region) as [_ Bound].
  exists base, r. split; [exact Cap|]. split; [exact Region|].
  cbn [ptr_addr]. rewrite W. lia.
Qed.

(** The native branch skips the access and makes no helper calls.
    The IR executes the first access and any following transparent
    instructions that continue. The final access can use another
    pointer into the same object. Its offset must account for the
    difference between the two addresses. *)
Theorem scheduled_forced_trap ge cfg b middle i tail j e m p q n rights al own raw a c
    native s failure out m' post e1 m1 proof pp delta off x why :
  let rest := middle ++ i :: tail in
  let check := scheduled_test p q n rights al own in
  let start := at_code cfg b (check :: raw :: rest) j e m in
  let bound := put q (WPtr (mkPtr a c)) e in
  let last := delta + off + fst (Validate.access_size_align x) in
  scheduled_agreement ge cfg b rest j e m p q n rights al own raw a c native s
    failure out m' post ->
  access_res m a c own rights al = Some ok ->
  access_res m a c n rights al = Some (RTrap why) ->
  raw_address a 0 = a -> 0 < own < n -> Runtime.objects_fit (m_regions m) ->
  transparent_run ge cfg bound m (raw :: middle) = Some (e1,m1) ->
  forcing_access ge e1 proof off i x ->
  lookup proof e1 = Some (WPtr pp) -> ptr_cap pp = c ->
  ptr_addr pp mod 2 ^ 64 = (a + delta) mod 2 ^ 64 ->
  Validate.near_offset last = true -> n <= last ->
  why = OutOfBounds /\
  (exists t, native = Some (Some failure,t,[]) /\ bytes t = bytes s /\ scratch_only s t) /\
  reachable ge start (deferred_code cfg b (i :: tail) j e1 m1 OutOfBounds) /\
  final ge (deferred_code cfg b (i :: tail) j e1 m1 OutOfBounds) (Trap (Early OutOfBounds)).
Proof.
  intros rest check start bound last Agree Own Whole W N Fit Prefix Kind Get Cap Addr Near End.
  unfold scheduled_agreement in Agree. rewrite Whole, Own in Agree.
  destruct Agree as [[-> Step] Branch]. split; [reflexivity|]. split; [exact Branch|].
  destruct (run_doomed_prefix ge cfg b j bound m (raw :: middle) (i :: tail) e1 m1
              OutOfBounds Prefix) as [Run Regions].
  split.
  - eapply rt_trans; [|exact Run]. apply rt_step, step_next. exact Step.
  - pose proof (short_object _ _ _ _ _ _ _ W N Fit Own Whole) as Short.
    pose proof (Doomed.doom_mem_persists _ _ _ _ _ Short
                  (Identity.persists_same _ _ Regions)) as Still.
    apply (force_fault _ _ _ _ _ _ _ _ _ _ _ _ _ Get Kind).
    intros r align.
    exact (Doomed.need_access_fails m1 _ _ _ pp delta off _ r align Still
             ltac:(now rewrite Regions) Cap Addr eq_refl Near End (Doomed.access_size_small x)).
Qed.
