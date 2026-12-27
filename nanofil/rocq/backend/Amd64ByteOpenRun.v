(** We run a byte function by name in a module that
    can supply arbitrary global data and runtime bindings.
    The body uses neither, so the same entry [[check]]
    determines the result in every such environment. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics.
From Backend Require Import Amd64Word Amd64ByteFamily Amd64ByteIR
  Amd64ByteIRSteps Amd64ByteIRResult Amd64ByteOpenReuse.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Calling the definition

    We look up the symbol in the final module and bind
    the argument with the interpreter's own frame constructor.
    The two blocks consume two units of fuel. *)

Definition named_call ge nm m p m' o :=
  exists f fr, find_fn ge (TAtom nm) = Some (Semantics.Defined f) /\
    call_frame f [WPtr p] = Some fr /\
    returns_from ge (mkConfig fr [] m 2) m' o.

Section Context.
Variable ge : genv.
Variable nm : string.
Variables n d : Z.
Variable m : mem.
Variable p : ptr.

Definition at_name c :=
  let fr := c_frame c in
  mkConfig (mkFrame (named_byte nm n d) (fr_env fr) (fr_locals fr) (fr_doomed fr) (fr_at fr))
    (c_callers c) (c_mem c) (c_fuel c).

Lemma named_entry m' o :
  find_fn ge (TAtom nm) = Some (Semantics.Defined (named_byte nm n d)) ->
  (named_call ge nm m p m' o <->
    returns_from ge (at_name (pending_check n d m p)) m' o).
Proof.
  intro Found.
  set (fr := mkFrame (named_byte nm n d) (arguments_of_byte p) [] None
    (Enter (TAtom "entry") None)).
  assert (Frame : call_frame (named_byte nm n d) [WPtr p] = Some fr) by reflexivity.
  rewrite <- (returns_after _ (mkConfig fr [] m 2) _ _ _ (eq_refl
    (Next (at_name (pending_check n d m p))))).
  split.
  - intros (f & other & Lookup & Start & Run).
    rewrite Found in Lookup. injection Lookup as <-.
    rewrite Frame in Start. now injection Start as <-.
  - intro Run. exists (named_byte nm n d),fr. auto.
Qed.

(** ## Changing the function in the frame

    The singleton execution already gives each intermediate
    frame. We check that the interpreter takes the same
    steps after changing the function name and environment.
    No step requests an allocation. *)

Definition at_result out :=
  match out with
  | Next c => Next (at_name c)
  | other => other
  end.

Definition same_step c :=
  step ge (at_name c) = at_result (step (byte_env n d) c).

Lemma same_check : same_step (pending_check n d m p).
Proof.
  unfold same_step. rewrite check_decision.
  cbn -[access_res raw_address named_byte].
  destruct (access_res _ _ _ _ _ _) as [[[]|why|why]|]; reflexivity.
Qed.

Lemma same_store : same_step (pending_store n d m p).
Proof.
  unfold same_step.
  cbn -[access_res raw_address store_bytes byte_function named_byte byte_env Z.modulo].
  destruct (access_res _ _ _ _ _ _) as [[[]|why|why]|]; reflexivity.
Qed.

Lemma same_read : same_step (pending_read n d m p).
Proof.
  unfold same_step.
  cbn -[int_load_res byte_function named_byte byte_env byte_written raw_address byte_value].
  destruct (int_load_res _ _ _ _) as [[v|why|why]|]; reflexivity.
Qed.

Lemma named_after c u m' o :
  same_step c -> step (byte_env n d) c = Next u ->
  (returns_from ge (at_name c) m' o <-> returns_from ge (at_name u) m' o).
Proof.
  intros Same NextStep. apply returns_after.
  unfold same_step in Same. now rewrite Same, NextStep.
Qed.

Lemma named_done c out m' o :
  same_step c -> step (byte_env n d) c = Done out ->
  (returns_from ge (at_name c) m' o <-> m' = c_mem c /\ o = out).
Proof.
  intros Same DoneStep. apply (returns_now ge (at_name c) m' o out).
  unfold same_step in Same. now rewrite Same, DoneStep.
Qed.

Theorem named_success_iff m' o :
  find_fn ge (TAtom nm) = Some (Semantics.Defined (named_byte nm n d)) ->
  0 <= d < 8 -> objects_fit (m_regions m) ->
  access_res m (ptr_addr p) (ptr_cap p) 8 Write 1 = Some ok ->
  (named_call ge nm m p m' o <->
    m' = byte_written n m p /\ o = Ret (WInt (byte_value n d))).
Proof.
  intros Found Range Fit Grant. pose proof (byte_grant_bounds _ _ Fit Grant) as Limits.
  assert (Zero : raw_address (ptr_addr p) 0 = ptr_addr p).
  { unfold raw_address. rewrite Z.add_0_r. apply Z.mod_small. lia. }
  assert (Check : step (byte_env n d) (pending_check n d m p) = Next (pending_store n d m p)).
  { now rewrite check_decision, Zero, Grant. }
  rewrite (named_entry _ _ Found), (named_after _ _ _ _ same_check Check),
    (named_after _ _ _ _ same_store (store_granted n d m p Zero Grant)),
    (named_after (after_store n d m p) (enter_read n d m p) _ _ eq_refl eq_refl),
    (named_after (enter_read n d m p) (compute_read n d m p) _ _ eq_refl eq_refl),
    (named_after (compute_read n d m p) _ _ _ eq_refl (byte_adds n d m p)),
    (named_after _ _ _ _ same_read (byte_reads n d m p Range Fit Grant)),
    (named_done (byte_return n d m p) _ _ _ eq_refl (byte_returns n d m p)).
  reflexivity.
Qed.

Theorem named_trap_iff why m' o :
  find_fn ge (TAtom nm) = Some (Semantics.Defined (named_byte nm n d)) ->
  0 <= ptr_addr p < 2 ^ 64 ->
  access_res m (ptr_addr p) (ptr_cap p) 8 Write 1 = Some (RTrap why) ->
  (named_call ge nm m p m' o <-> m' = m /\ o = Trap why).
Proof.
  intros Found Address Denied. rewrite (named_entry _ _ Found).
  apply named_done; [exact same_check|].
  rewrite check_decision. unfold raw_address. now rewrite Z.add_0_r, Z.mod_small, Denied.
Qed.

End Context.
