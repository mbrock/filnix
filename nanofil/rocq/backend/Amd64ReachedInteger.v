(** The [[interpreter]] can reach a check in a callee or after
    a loop. We recover its block and instruction index, then
    locate the checked load or store in the compiled function.
    The preceding pointer calculation must stay separate. A
    [[half_check|half check]] always has this property. *)

From Stdlib Require Import List ZArith Bool.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Walk
  Runtime Single Chain.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Layout Abi Regs EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Frame Amd64Checks Amd64Access Amd64Flow Amd64IR Amd64Pair
  Amd64RawLoad Amd64RawStore Amd64Reused Amd64ReusedCheck Amd64AllocatedHome
  Amd64AllocatedPair Amd64AllocatedLoad Amd64AllocatedStore Amd64AllocatedSlice
  Amd64Layout Amd64Survives Amd64SelectedAccess Amd64CheckedSlice Amd64HalfReach.
From Backend Require Fuse.
Import ListNotations.
Import InterpHull.P.I.RM.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Recovering the source position

    A running frame carries the suffix of its current block.
    The compiled code is fixed by that block and the selected
    instruction. A caller can supply a machine state after we
    have located the lines. *)

Lemma reached_position md globals main args initial m fuel s0 cfg s l ins j :
  let ge := mkGenv md globals InterpRuntime.free in
  let fr := c_frame cfg in
  let f := fr_fn fr in
  checked_module md -> In (IFunc main) md -> call_frame main args = Some initial ->
  InterpRuntime.ready s0 m -> mreachable ge (mkConfig initial [] m fuel,s0) (cfg,s) ->
  fr_at fr = Exec l ins j ->
  In (IFunc f) md /\ exists b k, In b (fn_blocks f) /\ b_label b = l /\
    skipn k (b_insts b) = ins /\ b_jump b = j.
Proof.
  intros ge fr f Md Main Call Ready Run At.
  destruct (InterpHull.S.run_sinv ge md _ _ _ _ _ _ _ Md eq_refl eq_refl Main Call Ready
    (InterpHull.mreachable_same _ _ _ Run)) as [[Shape _] _].
  destruct (shaped_exec _ _ _ _ _ Shape At)
    as [Fn [_ [b [k [Found [_ [Tail Jump]]]]]]].
  split; [exact Fn|]. exists b,k.
  destruct (find_block_in _ _ _ Found) as [Block Label]. auto.
Qed.

Definition at_reached_access sy cfg pl code l side n rights al ac
    (spec : rctx -> list line -> Prop) :=
  let f := fr_fn (c_frame cfg) in
  exists b, In b (fn_blocks f) /\ b_label b = l /\
    at_access sy f pl code b side n rights al ac (fun rc _ => spec rc).

(** The source position supplies the span and access rights.
    Reaching that position also supplies the earlier check
    whenever the compiler omits a comparison. *)
Theorem reached_separate md globals main args initial m fuel s0 cfg s l rest j
    p q earlier side n rights al raw ac x need sy pl code (spec : rctx -> list line -> Prop) :
  let ge := mkGenv md globals InterpRuntime.free in
  let fr := c_frame cfg in
  let test := aligned_test p q earlier side n rights al in
  checked_module md -> In (IFunc main) md -> call_frame main args = Some initial ->
  InterpRuntime.ready s0 m -> mreachable ge (mkConfig initial [] m fuel,s0) (cfg,s) ->
  fr_doomed fr = None -> fr_at fr = Exec l (test :: raw :: rest) j ->
  Validate.raw_access raw = Some (q,x,0,need) ->
  Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac ->
  Fuse.access_offset ac = 0 -> access_place ac = AtValue (Tmp p) ->
  requires_separate (plan_reads pl) p side ac ->
  lower_function sy (fr_fn fr) = Some pl -> function_code_allocated sy (fr_fn fr) pl = Some code ->
  (forall rc i, context_selection sy (fr_fn fr) pl rc -> origin_layout (rc_cx rc) ->
    slots_laid_out (rc_cx rc) ->
    supported_check n al -> covers_operand x need n rights al ->
    (forall u a base c, lookup p (fr_env fr) = Some (WPtr (mkPtr a c)) ->
      heap_operand (rc_cx rc) u (c_mem cfg) a n base c None ->
      test_inputs (fr_env fr) p earlier side a c /\
      heap_operand (rc_cx rc) u (c_mem cfg) a n base c side) ->
    spec rc (reinst_lines rc l (EPlain i (PInst (FFused (aligned_check side n rights al) ac))))) ->
  at_reached_access sy cfg pl code l side n rights al ac spec.
Proof.
  intros ge fr test Md Main Call Ready Run Clear At Raw Select Zero Place Separate Lower Emit Prove.
  destruct (reached_position md globals main args initial m fuel s0 cfg s l _ j
    Md Main Call Ready Run At) as [Fn [b [k [Block [Label [Here _]]]]]].
  exists b. split; [exact Block|]. split; [exact Label|].
  refine (proj2 (proj2 (checked_slice sy md (fr_fn fr) pl code b k raw rest p q earlier
    side n rights al ac x need (fun rc _ => spec rc)
    Md Fn Block Here Raw Select Zero Lower Emit _))).
  intros rc body ei Context Layout Origin Span Cover Choice.
  destruct (separate_choice _ _ _ _ _ _ _ _ _ Place Separate Choice) as [i ->].
  rewrite Label. apply (Prove rc i Context Origin Layout Span Cover).
  intros u a base c Ptr Obj.
  exact (reached_test_inputs md globals main args initial m fuel s0 cfg s
    l p q earlier side n rights al (raw :: rest) j a c _ u base
    Md Main Call Ready Run Clear At Ptr Obj).
Qed.

(** ## Executing the selected instructions

    The result compares the two steps from the reached
    configuration with the actual assembly lines. A trap leaves
    the frame and memory intact. Success can update an integer
    home or store into the object's payload. *)

Local Lemma current_pair ge cfg l rest j p q earlier side n rights al raw ac
    rt hs rc i s verdict failure out m' post :
  let test := aligned_test p q earlier side n rights al in
  let ei := EPlain i (PInst (FFused (aligned_check side n rights al) ac)) in
  let fr := c_frame cfg in
  fr_doomed fr = None -> fr_at fr = Exec l (test :: raw :: rest) j ->
  supported_check n al ->
  Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac ->
  Fuse.access_offset ac = 0 ->
  allocated_pair_agrees ge cfg l rest j (fr_env fr) (c_mem cfg) test raw rt hs rc i s
    verdict failure out m' post ->
  agree verdict (two_steps ge cfg) (run_flow rt hs (reinst_lines rc l ei) s)
    s failure (at_code cfg l rest j out m') post.
Proof.
  intros test ei fr Clear At N Select Zero Pair.
  pose proof (Amd64AllocatedSlice.selected_access ge cfg l rest j (fr_env fr) (c_mem cfg)
    p q earlier side n rights al raw ac rt hs rc i s _ _ _ _ _ N Select Zero Pair) as Exec.
  fold test in Exec. unfold fr in Exec. now rewrite (current_code cfg _ _ _ Clear At) in Exec.
Qed.

Theorem reached_integer_load md globals main args initial m fuel s0 cfg s l rest j
    p q earlier side n rights al d t k z sy pl code :
  let ge := mkGenv md globals InterpRuntime.free in
  let fr := c_frame cfg in
  let e := fr_env fr in
  let test := aligned_test p q earlier side n rights al in
  let raw := Let d k (RawLoad t 0) [Tmp q] in
  let ac := ALoad d k t 0 (AtValue (Tmp p)) in
  checked_module md -> In (IFunc main) md -> call_frame main args = Some initial ->
  InterpRuntime.ready s0 m -> mreachable ge (mkConfig initial [] m fuel,s0) (cfg,s) ->
  fr_doomed fr = None -> fr_at fr = Exec l (test :: raw :: rest) j ->
  integer_load t k = Some z -> requires_separate (plan_reads pl) p side ac ->
  lower_function sy (fr_fn fr) = Some pl -> function_code_allocated sy (fr_fn fr) pl = Some code ->
  at_reached_access sy cfg pl code l side n rights al ac (fun rc lines =>
    let cx := rc_cx rc in
    forall rt hs u a base c live loc,
    lookup p e = Some (WPtr (mkPtr a c)) ->
    frame_encodable cx -> frame_placed cx u -> allocated_pointer rc u p a base ->
    heap_operand cx u (c_mem cfg) a n base c None ->
    (access_res (c_mem cfg) a c n rights al = Some ok ->
      allocated_represents rc live e u /\ key_pm_loc rc (KTmp d) = Some loc) ->
    let val := loaded_integer t k (load_bytes (c_mem cfg) a (Z.of_nat (size_bytes z))) in
    let out := put d (WInt val) (put q (WPtr (mkPtr a c)) e) in
    agree (access_res (c_mem cfg) a c n rights al) (two_steps ge cfg)
      (run_flow rt hs lines u) u (failure_label_aligned cx n rights al)
      (at_code cfg l rest j out (c_mem cfg))
      (fun v trace => trace = [] /\ home_written rc u v d loc val /\ mapped v = mapped u /\
        allocated_represents rc (allocated_after rc live d) out v /\
        forall g, g <> RAX -> g <> RCX -> g <> RDX -> outside_register g loc ->
          regs v g = regs u g)).
Proof.
  intros ge fr e test raw ac Md Main Call Ready Run Clear At Width Separate Lower Emit.
  assert (Select : Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac).
  { cbn [raw Fuse.proven_access]. unfold name_eqb. rewrite term_eqb_refl. destruct k; reflexivity. }
  refine (reached_separate md globals main args initial m fuel s0 cfg s l rest j
    p q earlier side n rights al raw ac (Validate.XLoad t) Read sy pl code _
    Md Main Call Ready Run Clear At eq_refl Select eq_refl eq_refl Separate Lower Emit _).
  intros rc i _ _ Slots N Cover Inputs cx rt hs u a base c live loc Ptr E F Home Obj Good.
  unfold covers_operand in Cover. rewrite (Amd64Reused.load_span t k z Width) in Cover.
  destruct Cover as [Size [Rights _]].
  destruct (Inputs u a base c Ptr Obj) as [Env Operand].
  exact (current_pair ge cfg l rest j p q earlier side n rights al raw ac rt hs rc i u
    _ _ _ _ _ Clear At N Select eq_refl
    (allocated_load_pair ge cfg l rest j e (c_mem cfg) p q earlier side d rt hs rc i u
      a base c live loc t k z n rights al Width N Size Rights Env Slots E F Home Operand Good)).
Qed.

(** A store reads its source only after the check passes. The
    machine and the IR then write the same bytes and preserve
    the live integers in the frame and registers. *)
Theorem reached_integer_store md globals main args initial m fuel s0 cfg s l rest j
    p q earlier side n rights al v w k z sy pl code :
  let ge := mkGenv md globals InterpRuntime.free in
  let fr := c_frame cfg in
  let e := fr_env fr in
  let test := aligned_test p q earlier side n rights al in
  let raw := RawStore w 0 v (Tmp q) in
  let ac := AStore w 0 v (AtValue (Tmp p)) in
  checked_module md -> In (IFunc main) md -> call_frame main args = Some initial ->
  InterpRuntime.ready s0 m -> mreachable ge (mkConfig initial [] m fuel,s0) (cfg,s) ->
  fr_doomed fr = None -> fr_at fr = Exec l (test :: raw :: rest) j ->
  integer_store_size w = Some z -> Semantics.width_value_class w = Some k ->
  requires_separate (plan_reads pl) p side ac ->
  lower_function sy (fr_fn fr) = Some pl -> function_code_allocated sy (fr_fn fr) pl = Some code ->
  at_reached_access sy cfg pl code l side n rights al ac (fun rc lines =>
    let cx := rc_cx rc in
    forall rt hs u a base c live val,
    lookup p e = Some (WPtr (mkPtr a c)) ->
    frame_encodable cx -> frame_placed cx u -> allocated_pointer rc u p a base ->
    heap_operand cx u (c_mem cfg) a n base c None ->
    let out := put q (WPtr (mkPtr a c)) e in
    (access_res (c_mem cfg) a c n rights al = Some ok ->
      allocated_represents rc live e u /\ operand_live live v /\
      value_x ge out k v = Some (WInt val)) ->
    let m' := store_bytes (c_mem cfg) a (Z.of_nat (size_bytes z)) val in
    agree (access_res (c_mem cfg) a c n rights al) (two_steps ge cfg)
      (run_flow rt hs lines u) u (failure_label_aligned cx n rights al)
      (at_code cfg l rest j out m')
      (fun t trace => trace = [] /\ scratch_only u t /\ allocated_represents rc live out t /\
        (forall x, bytes t x = write_at z (bytes u) a val x) /\
        (forall x, bytes u x = m_bytes (c_mem cfg) x -> bytes t x = m_bytes m' x))).
Proof.
  intros ge fr e test raw ac Md Main Call Ready Run Clear At Width K Separate Lower Emit.
  assert (Select : Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac).
  { cbn [raw Fuse.proven_access]. unfold name_eqb. now rewrite term_eqb_refl. }
  refine (reached_separate md globals main args initial m fuel s0 cfg s l rest j
    p q earlier side n rights al raw ac (Validate.XWidth w) Write sy pl code _
    Md Main Call Ready Run Clear At eq_refl Select eq_refl eq_refl Separate Lower Emit _).
  intros rc i _ _ Slots N Cover Inputs cx rt hs u a base c live val Ptr E F Home Obj out Good.
  unfold covers_operand in Cover. rewrite (Amd64Reused.store_span w z Width) in Cover.
  destruct Cover as [Size [Rights _]].
  destruct (Inputs u a base c Ptr Obj) as [Env Operand].
  exact (current_pair ge cfg l rest j p q earlier side n rights al raw ac rt hs rc i u
    _ _ _ _ _ Clear At N Select eq_refl
    (allocated_store_pair ge cfg l rest j e (c_mem cfg) p q earlier side v rt hs rc i u
      a base c live w k z val n rights al Width K N Size Rights Env Slots E F Home Operand Good)).
Qed.
