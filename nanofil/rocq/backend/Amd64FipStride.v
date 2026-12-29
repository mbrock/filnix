(** Each active procedure needs room for its frame and
    for nested calls. We derive a uniform upper bound for
    one frame from the checked file. A caller can use this
    bound to reserve stack space for a chosen call depth. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Plan Layout Emit Regs Checks Compile Amd64Labels
  Amd64AuditWorld Amd64AuditCompiler Amd64AuditOptimized Amd64FipStack
  Amd64FipCompiler Amd64FipProfiles Amd64FipDirectory Amd64FipChecked.
Import ListNotations.
Local Open Scope Z_scope.

(** ## The largest declared frame

    Each procedure needs at least 24 bytes. This includes
    the saved base pointer and scratch space. For a file
    with no procedures we keep 24 as the default. *)

Definition required_stride file :=
  fold_right (fun p d => Z.max (stack_depth (profile_bounds p)) d) 24 (profiles file).

Lemma stride_bound file limit :
  required_stride file <= limit <->
  24 <= limit /\ forall p, In p (profiles file) -> stack_depth (profile_bounds p) <= limit.
Proof.
  unfold required_stride. induction (profiles file) as [|p ps IH].
  - cbn [fold_right In]. tauto.
  - cbn [fold_right In]. rewrite Z.max_lub_iff, IH.
    split.
    + intros [Here [Small Rest]]. split; [exact Small|].
      intros q [<-|Member]; [exact Here|exact (Rest _ Member)].
    + intros [Small All]. split; [apply All; now left|]. split; [exact Small|].
      intros q Member. apply All. now right.
Qed.

Lemma required_stride_frame file p :
  In p (profiles file) -> stack_depth (profile_bounds p) <= required_stride file.
Proof. exact (proj2 (proj1 (stride_bound file _) (Z.le_refl _)) p). Qed.

Theorem required_stride_smallest rounds limit file :
  24 <= limit -> checked_profiles rounds limit file = true ->
  required_stride file <= limit.
Proof.
  intros Small Accepted. apply stride_bound. split; [exact Small|].
  intros p Here. exact (proj2 (proj1 (profile_frame _ _ _ _ Accepted Here))).
Qed.

(** ## Reusing the check

    A caller may initially choose a large limit. We show
    that the same file also passes with the derived stride.
    The client can report this value without rerunning the
    checker. *)

Lemma profiles_tight rounds limit file :
  checked_profiles rounds limit file = true ->
  checked_profiles rounds (required_stride file) file = true.
Proof.
  unfold checked_profiles. rewrite !andb_true_iff, !forallb_forall. intros [Labels All].
  split; [exact Labels|].
  intros p Here.
  pose proof (All _ Here) as Valid. unfold check_profile in Valid |- *.
  cbv zeta in Valid |- *. rewrite !andb_true_iff, !Z.leb_le in Valid |- *.
  pose proof (required_stride_frame _ _ Here). tauto.
Qed.

Lemma audit_profiles_tight rounds limit md outputs file :
  audit_profiles rounds limit md outputs = Some file ->
  audit_profiles rounds (required_stride file) md outputs = Some file.
Proof.
  unfold audit_profiles. cbv zeta.
  destruct (describe_module md) as [ps|]; [|discriminate].
  destruct (negb (existsb is_todo (output_lines outputs)) && unique_profiles ps) eqn:Ready; [|discriminate]. cbn [andb].
  destruct (checked_profiles rounds limit _) eqn:Accepted; [|discriminate].
  intro Success. injection Success as <-. now rewrite (profiles_tight _ _ _ Accepted).
Qed.

Theorem rooted_compile_tight optimized rounds limit mode source md outputs file :
  rooted_compile optimized rounds limit mode source = Some (md,outputs,file) ->
  rooted_compile optimized rounds (required_stride file) mode source = Some (md,outputs,file).
Proof.
  unfold rooted_compile.
  destruct (allocate_ir _ _ _) as [| |parts]; try discriminate.
  destruct (Amd64Compiled.force_pieces parts) as [pieces|]; [|discriminate].
  destruct (final_ir _ _ _) as [final|]; [|discriminate].
  destruct (audit_profiles rounds limit _ _) as [candidate|] eqn:Passed; [|discriminate].
  intro Success. injection Success as <- <- <-. now rewrite (audit_profiles_tight _ _ _ _ _ Passed).
Qed.

(** For a fixed call height this is exactly the lower
    bound on the number of bytes below the caller's stack
    pointer in the reservation. *)

Definition stack_budget file p height :=
  stack_depth (profile_bounds p) + Z.of_nat height * required_stride file.

Lemma budget_spec file p height area w :
  stride area = required_stride file ->
  (floor area + Z.of_nat height * stride area <= sp w - stack_depth (profile_bounds p) <->
   stack_budget file p height <= sp w - floor area).
Proof. intros ->. unfold stack_budget. lia. Qed.

(** ## Choosing the reservation

    The smallest interval for this budget ends just
    above the return word. A caller checks that the
    space below its stack pointer is available and
    separate from the thread and the heap. This is a
    space bound. The machine tests mappings on use. *)

Definition caller_area file p height w :=
  StackArea (sp w - stack_budget file p height) (sp w + 8) (required_stride file).

Definition caller_space file p height w :=
  let base := sp w - stack_budget file p height in
  0 <= base /\ sp w mod 16 = 8 /\
  (thread w + 24 <= base \/ sp w + 8 <= thread w) /\
  forall b obj, object_region b (m_regions (objects w)) = Some obj ->
    Z.max (Values.addr b) (r_end obj) <= base \/ sp w + 8 <= Values.addr b - 16.

Lemma necessary_space area file p height w :
  stride area = required_stride file ->
  rooted_stack area (profile_bounds p) height w ->
  caller_space file p height w.
Proof.
  intros Size [Layout Fit].
  pose proof (proj1 (budget_spec _ _ _ _ _ Size) (room_below _ _ _ _ Layout)) as Budget.
  pose proof (in_space _ _ _ _ Layout). pose proof (room_above _ _ _ _ Layout).
  unfold caller_space. cbv zeta.
  split; [lia|]. split; [exact (entry_alignment _ _ _ _ Layout)|]. split.
  - pose proof (thread_outside _ _ _ _ Layout). lia.
  - intros b obj Found. pose proof (heap_outside _ _ _ _ Layout _ _ Found). lia.
Qed.

Lemma reserve_caller rounds limit file name p height w :
  checked_profiles rounds limit file = true -> select_profile file name = Some p ->
  well_placed (profile_bounds p) w -> caller_space file p height w ->
  rooted_stack (caller_area file p height w) (profile_bounds p) height w.
Proof.
  intros Checked Selected Fit (Base & Aligned & Thread & Heap).
  pose proof (proj1 (profile_found _ _ _ Selected)) as Here.
  destruct (profile_frame _ _ _ _ (profiles_tight _ _ _ Checked) Here)
    as (Size & Alignment & _).
  split; [|exact Fit]. constructor.
  - destruct Fit. constructor; try assumption. intros r [].
  - exact (conj Base (stack_top _ _ Fit)).
  - exact Size.
  - exact Alignment.
  - exact Aligned.
  - unfold caller_area, stack_budget. cbn [floor stride]. lia.
  - apply Z.le_refl.
  - exact Thread.
  - exact Heap.
Qed.

(** The caller can supply exactly this interval to the
    entry theorem. It needs no bound on the number of
    loop iterations or on sequential calls. *)

Theorem rooted_caller optimized rounds limit mode source md outputs file name p height w :
  rooted_compile optimized rounds limit mode source = Some (md,outputs,file) ->
  select_profile file name = Some p ->
  well_placed (profile_bounds p) w -> caller_space file p height w ->
  rooted_stack (caller_area file p height w) (profile_bounds p) height w /\
  profile_guarantee (required_stride file) file p.
Proof.
  unfold rooted_compile.
  destruct (allocate_ir _ _ _) as [| |parts]; try discriminate.
  destruct (Amd64Compiled.force_pieces parts) as [pieces|]; [|discriminate].
  destruct (final_ir _ _ _) as [final|]; [|discriminate].
  destruct (audit_profiles rounds limit _ _) as [candidate|] eqn:Passed; [|discriminate].
  intros Success Selected Fit Room. injection Success as <- <- <-.
  destruct (audited_profiles _ _ _ _ _ Passed) as (_ & Checked & _).
  split; [exact (reserve_caller _ _ _ _ _ _ _ Checked Selected Fit Room)|].
  destruct (profile_found _ _ _ Selected) as [_ ->].
  exact (checked_guarantee _ _ _ _ (profiles_tight _ _ _ Checked) Selected).
Qed.
