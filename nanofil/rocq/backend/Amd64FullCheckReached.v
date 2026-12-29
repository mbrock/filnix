(** The [[validator]] rules out stale bounds when a program
    reaches a [[renew|renewal]]. We use this result to compare
    two ways of implementing the renewal. The Prolog emitter
    tests the current object's flags. The Rocq backend also
    reads its upper bound and checks the address again. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Ops Runtime Semantics Maps Cfg Validate
  Walk Invariant Single Soundness.
From Nanofil Require Renew.
From Backend Require Import Asm Layout EmitInst Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Checks Amd64FullCheckSemantics.
From Backend Require Fuse.
Import ListNotations.
Import InterpSound.GD.G.H.P.I.RM.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** ## The reached instruction

    We consider the active frame before a scheduled check
    has recorded a deferred trap. Replacing a renewal with a
    full check preserves the whole instruction result, including
    the exact reason for a trap. *)

Local Lemma healthy_step ge cfg l i rest j why :
  fr_doomed (c_frame cfg) = None -> fr_at (c_frame cfg) = Exec l (i :: rest) j ->
  inst_step ge (c_frame cfg) (c_mem cfg) i = Some (IStop (Unchecked why)) ->
  Semantics.step ge cfg = Semantics.Done (Unchecked why).
Proof.
  intros Clear At Bad. unfold Semantics.step. rewrite At, Clear. cbv zeta.
  rewrite Bad. cbn beta iota.
  assert (E : doomed_result ge (c_frame cfg) (c_mem cfg) i (IStop (Unchecked why))
     = Some (IStop (Unchecked why),None)).
  { unfold doomed_result. rewrite Clear.
    destruct i as [q k o args| | | | | | | | | | ]; try reflexivity.
    destruct k; try reflexivity. destruct o; try reflexivity.
    destruct args as [|x [|y ys]]; reflexivity. }
  rewrite E. reflexivity.
Qed.

Local Lemma reached_safe md globals main args initial m fuel s0 cfg s l i rest j out :
  let ge := mkGenv md globals InterpRuntime.free in
  let fr := c_frame cfg in
  checked_module md -> In (IFunc main) md -> call_frame main args = Some initial ->
  InterpRuntime.ready s0 m -> mreachable ge (mkConfig initial [] m fuel,s0) (cfg,s) ->
  fr_doomed fr = None -> fr_at fr = Exec l (i :: rest) j ->
  inst_step ge fr (c_mem cfg) i = Some out ->
  (exists classes, valid_inst md classes i = true) /\
  (forall why, out <> IStop (Unchecked why)).
Proof.
  intros ge fr Md Main Call Ready Run Clear At ExecI. split.
  - destruct (InterpSound.GD.G.H.S.run_sinv ge md _ _ _ _ _ _ _
      Md eq_refl eq_refl Main Call Ready (InterpSound.GD.G.H.mreachable_same _ _ _ Run))
      as [[Shape _] _].
    destruct (shaped_exec _ _ _ _ _ Shape At)
      as [Fn [_ [b [k [Found [_ [Here _]]]]]]].
    apply (Renew.inst_valid _ _ b _ Md Fn (proj1 (find_block_in _ _ _ Found))).
    rewrite <- (firstn_skipn k (b_insts b)). apply in_or_app. right.
    rewrite <- Here. left. reflexivity.
  - intros why ->. apply (interp_valid_no_unchecked md globals main args initial m
      fuel s0 cfg s why Md Main Call Ready Run).
    exact (healthy_step _ _ _ _ _ _ _ Clear At ExecI).
Qed.

Theorem reached_full_check md globals main args initial m fuel s0 cfg s l i rest j out :
  let ge := mkGenv md globals InterpRuntime.free in
  let fr := c_frame cfg in
  checked_module md -> In (IFunc main) md -> call_frame main args = Some initial ->
  InterpRuntime.ready s0 m -> mreachable ge (mkConfig initial [] m fuel,s0) (cfg,s) ->
  fr_doomed fr = None -> fr_at fr = Exec l (i :: rest) j ->
  scheduled i = false ->
  inst_step ge fr (c_mem cfg) i = Some out ->
  inst_step ge fr (c_mem cfg) (Fuse.prepared_check i) = Some out.
Proof.
  intros ge fr Md Main Call Ready Run Clear At Ordinary ExecI.
  destruct (reached_safe md globals main args initial m fuel s0 cfg s l i rest j out
    Md Main Call Ready Run Clear At ExecI) as [[classes Valid] Safe].
  pose proof (InterpRuntime.freed_bounds _ _ (mreachable_ready ge _ _ eq_refl Run Ready))
    as Empty.
  exact (full_check_step _ _ _ _ _ _ _ Empty Valid Ordinary ExecI Safe).
Qed.

(** ## The flags test

    The fast path tests the free bit on reads and both the
    free and read-only bits on writes. A live object whose
    bounds shrank past the current address would distinguish
    the two paths. Such a renewal would stop the interpreter
    with an [[unchecked]] span. *)

Definition renewal (q first : name) (last : option name) lo hi r al p :=
  match last with
  | None => Let q A (Renew lo hi r al) [Tmp first;p]
  | Some high => Let q A (RenewHull lo hi r al) [Tmp first;Tmp high;p]
  end.

Local Lemma renewal_result ge fr m q first last lo hi r al v p out :
  value_x ge (fr_env fr) P v = Some (WPtr p) ->
  inst_step ge fr m (renewal q first last lo hi r al v) = Some out ->
  (forall why, out <> IStop (Unchecked why)) ->
  exists chk result,
    access_res m (raw_address (ptr_addr p) lo) (ptr_cap p) (hi-lo) r al = Some chk /\
    renew_res chk p m = Some result /\ (forall why, result <> RUnchecked why).
Proof.
  intros Pointer ExecI Safe. destruct last as [high|].
  all: cbn [renewal inst_step op_arg_classes map2_option] in ExecI.
  all: rewrite Pointer in ExecI.
  all: repeat match type of ExecI with
       | context [value_x ?g ?e ?k ?v] =>
           destruct (value_x g e k v) as [[]|]; try discriminate ExecI
       end.
  all: cbn [op_res op_res_int] in ExecI.
  all: try (injection ExecI as <-; exfalso; eapply Safe; reflexivity).
  all: match type of ExecI with context [if ?c then _ else _] => destruct c end.
  all: try (injection ExecI as <-; exfalso; eapply Safe; reflexivity).
  all: destruct (access_res _ _ _ _ _ _) as [chk|] eqn:Access; [|discriminate].
  all: destruct (renew_res _ _ _) as [result|] eqn:Renew; [|discriminate].
  all: exists chk, result; split; [reflexivity|split; [exact Renew|]].
  all: intros why ->; injection ExecI as <-; exact (Safe why eq_refl).
Qed.

Lemma flags_agree m p a n r al b reg ro chk result :
  0 < n -> (r_life reg = Freed -> r_end reg = addr b) ->
  object_region b (m_regions m) = Some reg -> ptr_cap p = object_cap b ro ->
  access_res m a (ptr_cap p) n r al = Some chk ->
  renew_res chk p m = Some result -> (forall why, result <> RUnchecked why) ->
  access_decision (Some chk) = Some (live_bit reg && negb (rights_write r && ro)).
Proof.
  intros Positive FreedEnd Found Cap Access Renew Safe.
  assert (Miss : chk = RTrap OutOfBounds \/ chk = RTrap Misaligned -> r_life reg = Freed).
  { intros [->| ->].
    all: cbn [renew_res] in Renew; rewrite Cap in Renew; destruct ro;
      cbn [object_cap] in Renew; rewrite Found in Renew;
      destruct (r_life reg); try reflexivity.
    all: injection Renew as <-; exfalso; exact (Safe Span eq_refl). }
  rewrite Cap in Access. destruct ro, r; unfold access_res, cap_access_res, object_cap in Access;
    rewrite Found in Access.
  all: destruct ((addr b <=? a) && (a + n <=? r_end reg)) eqn:Bounds; injection Access as <-.
  all: try (unfold live_bit; rewrite (Miss (or_introl eq_refl)); reflexivity).
  all: assert (Life : r_life reg = Live) by
    (rewrite andb_true_iff, !Z.leb_le in Bounds; destruct (r_life reg) eqn:E;
      [reflexivity|specialize (FreedEnd eq_refl); lia]).
  all: unfold live_bit; rewrite Life; try reflexivity.
  all: unfold readonly_access_res, aligned_res in *; destruct (a mod al =? 0); try reflexivity.
  all: specialize (Miss (or_intror eq_refl)); congruence.
Qed.

(** We start both fragments with the current pointer in the
    address registers. For every choice of unspecified flags,
    they take the same failure branch or both fall through.
    Each preserves memory and all registers except the scratch
    register [%rdx]. *)

Theorem reached_renewal_agreement md globals main args initial m fuel s0 cfg s l rest j
    q first last lo hi r al v p out cx t base reg ro :
  let ge := mkGenv md globals InterpRuntime.free in
  let fr := c_frame cfg in
  let i := renewal q first last lo hi r al v in
  let k := mkKind (hi-lo) (rights_write r) al in
  let fail := check_fail_label cx k in
  checked_module md -> In (IFunc main) md -> call_frame main args = Some initial ->
  InterpRuntime.ready s0 m -> mreachable ge (mkConfig initial [] m fuel,s0) (cfg,s) ->
  fr_doomed fr = None -> fr_at fr = Exec l (i :: rest) j ->
  inst_step ge fr (c_mem cfg) i = Some out ->
  value_x ge (fr_env fr) P v = Some (WPtr p) ->
  get_reg S64 RAX t = raw_address (ptr_addr p) lo -> ptr_cap p = object_cap base ro ->
  object_region base (m_regions (c_mem cfg)) = Some reg -> header_at t (addr base) reg ro ->
  supported_check (hi-lo) al ->
  exists pass,
    access_decision (access_res (c_mem cfg) (get_reg S64 RAX t) (ptr_cap p)
      (hi-lo) r al) = Some pass /\
    decides (access_check cx k) t fail pass /\
    decides [ins "test" "b" [imm (if rights_write r then 6 else 4); mem (-2) "rcx"];
             ins0 "jnz" [sym fail]] t fail pass.
Proof.
  intros ge fr i k fail Md Main Call Ready Run Clear At ExecI Pointer Address Cap Found Header Size.
  destruct (reached_safe md globals main args initial m fuel s0 cfg s l i rest j out
    Md Main Call Ready Run Clear At ExecI) as [_ Safe].
  destruct (renewal_result ge fr (c_mem cfg) q first last lo hi r al v p out
    Pointer ExecI Safe) as (chk & result & Access & Renew & SafeResult).
  pose proof (flags_agree _ _ _ _ _ _ _ _ _ _ _ (proj1 (proj1 Size))
    (freed_end _ _ _ _ Header) Found Cap Access Renew SafeResult) as Agree.
  destruct (access_check_correct cx t (c_mem cfg) base reg ro (hi-lo) r al Header Found Size)
    as (pass & Decision & Full).
  rewrite Address, <- Cap, Access in Decision. rewrite Agree in Decision.
  injection Decision as <-.
  exists (live_bit reg && negb (rights_write r && ro)).
  split; [rewrite Address, Access; exact Agree|].
  split; [exact Full|exact (lower_flags_decide _ _ _ _ _ _ Header)].
Qed.
