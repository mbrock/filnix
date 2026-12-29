(** The [[validator]] protects the caller even when an [[external-call]]
    frees an object that the caller checked. We use the same proof at
    the next instruction as the labelled machine uses. We need the
    bounds of objects there, but no runtime allocation cursor. *)

From Stdlib Require Import List Relations ZArith.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Runtime Ops Semantics Machine Validate
  Dominance Interval Sites Coverage Walk Steps Invariant Persistence Identity Single Evidence
  Chain Renew Guard Doomed Soundness ExternalCalls ExternalMachine ExternalSoundness.
From Backend Require Import Located LocatedAllocation LocatedLive LocatedNeed Gimso SelectDriver SelectLiveness
  LocatedReuse LocatedForward OpenIR OpenReplay.
Import ListNotations.
Local Open Scope Z_scope.
Module Outside := ExternalSound InterpRuntime Returns.

Lemma justified_no_unchecked ge md c why : checked_module md ->
  (forall x m w m', ge_free ge x m <> Some (RUnchecked w,m')) ->
  regions_ok (c_mem c) -> justified ge md c -> Semantics.step ge c <> Done (Unchecked why).
Proof.
  intros V Free [Fit Empty] (Scope & Facts & Pending) Stop.
  destruct (fr_doomed (c_frame c)) as [reason|] eqn:D.
  - assert (Bad : fr_doomed (c_frame c) <> None) by congruence.
    exact (doomed_step_checked ge md c why V Bad (proj1 (proj1 Scope)) (Pending Bad) Stop).
  - destruct (step_unchecked_inst _ _ _ D Stop) as (l & i & rest & j & At & Fail).
    destruct (shaped_exec _ _ _ _ _ (proj1 (proj1 Scope)) At) as (M & _ & b & k & B & _ & Suffix & _).
    assert (Member : In i (b_insts b)).
    { rewrite <- (firstn_skipn k (b_insts b)). apply in_or_app. right. rewrite <- Suffix. now left. }
    pose proof (raw_tmp _ _ _ _ V M (proj1 (find_block_in _ _ _ B)) Member) as Raw.
    pose proof (Outside.guard_checked ge md c 0 V Facts Scope D l i rest j At why) as Guard.
    pose proof (ir_reuse _ _ _ _ _ _ _ _ why V (proj1 Scope) Fit Empty D At) as Reuse.
    assert (Access : raw_access i <> None \/ (exists r cl args, i = RawCall r cl args) ->
      inst_step ge (c_frame c) (c_mem c) i <> Some (IStop (Unchecked why))).
    { destruct Facts as [(_ & _ & [Bad|Point]) _]; cbn in *; [congruence|].
      intros [Has|(r & cl & args & ->)].
      - destruct (raw_access i) as [[[[q x] off] need]|] eqn:A; [|contradiction].
        destruct (permission _ _ _ _ _ _ _ _ _ _ _ _ V (proj1 Scope) Point Fit D At A) as (p & Q & Pass).
        exact (access_ok_not_unchecked _ _ _ _ _ _ _ _ _ _ A Q Pass).
      - destruct (InterpPersistence.I.point_ok_exec_inv _ _ _ _ _ _ _ Point At)
          as (_ & blk & out & pos & _ & _ & _ & _ & _ & Pos).
        destruct Pos as [(live & Walk & _) | (a & tail & live & Eq & _ & _ & Pair)].
        + destruct (walks_cons _ _ _ _ _ Walk) as (tail & next & Check & _).
          rewrite raw_call_alone in Check. discriminate.
        + injection Eq as <- _. destruct Pair as [(fa & pre & [Cover|Eq] & _) | (_ & r' & q & xs & p & Eq & Q & Pass)];
            try discriminate. injection Eq as -> -> ->. exact (raw_call_checked _ _ _ _ _ _ _ _ Free Q Pass). }
    destruct (inst_unchecked_source _ _ _ _ _ Fail)
      as [(q & kc & o & args & -> & Ho) | [(wd & off & v & a & ->) | [(off & v & a & es & ->) |
          [(r & cl & args & ->) | (r & g & args & x & m' & -> & _ & Hf)]]]].
    + destruct o; try discriminate Ho.
      all: solve [apply Access; [left; apply Raw; eauto 10 | exact Fail]
                 | apply Reuse; [unfold reuse_form; eauto 12 | exact Fail]
                 | apply Guard; [unfold guard_form; eauto 10 | exact Fail]].
    + exact (Access (or_introl (Raw ltac:(right; right; left; do 4 eexists; reflexivity))) Fail).
    + exact (Access (or_introl (Raw ltac:(right; right; right; left; do 4 eexists; reflexivity))) Fail).
    + exact (Access (or_intror (ex_intro _ r (ex_intro _ cl (ex_intro _ args eq_refl)))) Fail).
    + exact (Free _ _ _ _ Hf).
Qed.

(** The labelled machine chooses fresh addresses through its runtime.
    The backend instead chooses any fresh address. Each core step must
    preserve object identities and leave the regions within bounds.
    [E_safe_memory] proves both facts for each import return. *)
Definition safe_run ge := clos_refl_trans config (fun c d =>
  open_step E_safe ge c d /\
  (step_rel ge c d -> persists (c_mem c) (c_mem d) /\ regions_ok (c_mem d))).

Lemma safe_run_preserves ge md c d : checked_module md -> ge_module ge = md ->
  safe_run ge c d -> regions_ok (c_mem c) /\ justified ge md c ->
  regions_ok (c_mem d) /\ justified ge md d.
Proof.
  intros V G Run. induction Run; auto. intros [Ok J]. destruct H as [Step Core].
  assert (Post : persists (c_mem x) (c_mem y) /\ regions_ok (c_mem y)).
  { destruct Step as [a b S|a site xs o m' e Site Args Safe Bind]; [now apply Core|].
    destruct (E_safe_memory _ _ _ _ _ _ Safe Ok) as (_ & New & Keep & _). now split. }
  destruct Post as [Keep New]. split; [exact New|].
  exact (justified_step _ _ _ _ _ V G Step Keep (proj1 Ok) (proj1 New) J).
Qed.

Module OpenSound (R : Runtime).
  Theorem valid_no_unchecked ge md f xs fr m fuel s0 c why :
    checked_module md -> ge_module ge = md -> ge_free ge = R.free ->
    In (IFunc f) md -> call_frame f xs = Some fr -> R.ready s0 m ->
    safe_run ge (mkConfig fr [] m fuel) c -> Semantics.step ge c <> Done (Unchecked why).
  Proof.
    intros V G Free M Frame Ready Run.
    destruct (safe_run_preserves _ _ _ _ V G Run (conj
      (conj (R.address_space _ _ Ready) (R.freed_bounds _ _ Ready))
      (justified_entry _ _ _ _ _ _ _ V M Frame))) as [Ok J].
    refine (justified_no_unchecked _ _ _ _ V _ Ok J). rewrite Free. exact R.free_checked.
  Qed.
End OpenSound.

Module OpenInterp := OpenSound InterpRuntime.
Theorem open_valid_no_unchecked ge md f xs fr m fuel s0 c why :
  checked_module md -> ge_module ge = md -> ge_free ge = InterpRuntime.free ->
  In (IFunc f) md -> call_frame f xs = Some fr -> InterpRuntime.ready s0 m ->
  safe_run ge (mkConfig fr [] m fuel) c -> Semantics.step ge c <> Done (Unchecked why).
Proof. exact (OpenInterp.valid_no_unchecked ge md f xs fr m fuel s0 c why). Qed.

(** A replay already carries the caller's evidence and memory bounds.
    It needs only the runtime's guarantee that freeing an object cannot
    itself report an [[unchecked]] error. *)
Theorem open_replay_no_unchecked E md ge call l why : checked_module md ->
  plain_module md -> no_dropped_reads md -> ge_module ge = md ->
  (forall x m w m', ge_free ge x m <> Some (RUnchecked w,m')) ->
  open_replay E md ge call l -> ~ lfinal ge (layout_of md) l (Unchecked why).
Proof.
  intros V Plain Reads <- Free (Fit & Empty & Replay) End.
  destruct (Replay V) as (c & fuel & init & first & _ & _ & Link & J).
  pose proof (proj2 (observe needed _ _ _ _ (needed_layout _ (proj1 V) Plain Reads) (proj1 V) Link) _ End) as Stop.
  assert (Mem : c_mem c = lc_mem l) by (inversion Link; reflexivity).
  exact (justified_no_unchecked _ _ _ _ V Free ltac:(rewrite Mem; now split) J Stop).
Qed.
