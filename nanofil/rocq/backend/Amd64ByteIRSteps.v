(** We follow the interpreter from function entry to the
    store and the later byte load. Each ordinary step fixes
    its successor, and the function never asks for a fresh
    allocation. This lets us determine the only possible
    final memory and outcome. *)

From Stdlib Require Import List String Bool ZArith Lia Relations.Relation_Operators.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics.
From Backend Require Import Amd64Word Amd64ByteFamily Amd64ByteIR.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Peeling off a step

    We consider all terminating executions in the small-step
    relation. When the interpreter produces a successor,
    every such execution must go through that successor.
    A final step fixes both observations immediately. *)

Definition returns_from ge c m o :=
  exists t, reachable ge c t /\ c_mem t = m /\ step ge t = Done o.

Lemma reachable_cases ge c t :
  reachable ge c t -> c = t \/ exists u, step_rel ge c u /\ reachable ge u t.
Proof.
  intro Path. induction Path as [c t Step|c|c v t First IH Last Tail].
  - right. exists t. split; [exact Step|apply rt_refl].
  - now left.
  - destruct IH as [->|(u & Step & Rest)].
    + exact Tail.
    + right. exists u. split; [exact Step|]. eapply rt_trans; eassumption.
Qed.

Lemma returns_after ge c u m o :
  step ge c = Next u ->
  (returns_from ge c m o <-> returns_from ge u m o).
Proof.
  intro Step. split.
  - intros (t & Path & Result). destruct (reachable_cases _ _ _ Path)
      as [->|(v & Move & Rest)].
    + destruct Result as [_ Final]. congruence.
    + inversion Move; subst; [|congruence].
      assert (v = u) by congruence. subst v. exists t. now split.
  - intros (t & Path & Result). exists t. split; [|exact Result].
    eapply rt_trans; [apply rt_step, step_next; exact Step|exact Path].
Qed.

Lemma returns_now ge c m o answer :
  step ge c = Done answer ->
  (returns_from ge c m o <-> m = c_mem c /\ o = answer).
Proof.
  intro Step. split.
  - intros (t & Path & Memory & Final). destruct (reachable_cases _ _ _ Path)
      as [->|(v & Move & Rest)].
    + split; congruence.
    + inversion Move; congruence.
  - intros [-> ->]. exists c. split; [apply rt_refl|]. now split.
Qed.

(** ## The entry block

    The incoming pointer binds the parameter. A successful
    [[check]] binds the same pointer to the proof temporary.
    A failed check ends the execution before the raw store. *)

Definition byte_frame n d e at_ := mkFrame (byte_function n d) e [] None at_.
Definition arguments_of_byte p := [(TAtom "p",WPtr p)].
Definition granted_byte p := put (TAtom "chk0") (WPtr p) (arguments_of_byte p).

Definition pending_check n d m p :=
  mkConfig (byte_frame n d (arguments_of_byte p) (Exec (TAtom "entry")
    [ir{ %"chk0" : A = (Check 0 8 Write 1) %"p" };
     ir{ store Wl [%"chk0" + 0] <- #n }] ir{ goto "next" })) [] m 1.

Definition pending_store n d m p :=
  mkConfig (byte_frame n d (granted_byte p) (Exec (TAtom "entry")
    [ir{ store Wl [%"chk0" + 0] <- #n }] ir{ goto "next" })) [] m 1.

Definition after_store n d m p :=
  mkConfig (byte_frame n d (granted_byte p) (Exec (TAtom "entry") [] ir{ goto "next" }))
    [] (byte_written n m p) 1.

Lemma byte_enter n d m p m' o :
  byte_run n d m p m' o <->
    returns_from (byte_env n d) (pending_check n d m p) m' o.
Proof.
  set (fr := byte_frame n d (arguments_of_byte p) (Enter (TAtom "entry") None)).
  assert (Frame : call_frame (byte_function n d) [WPtr p] = Some fr) by reflexivity.
  rewrite <- (returns_after _ (mkConfig fr [] m 2) _ _ _ (eq_refl
    (Next (pending_check n d m p)))).
  split.
  - intros (other & t & Found & Run). rewrite Frame in Found. injection Found as <-.
    now exists t.
  - intros (t & Run). exists fr,t. now split.
Qed.

Lemma check_decision n d m p :
  step (byte_env n d) (pending_check n d m p) =
  match access_res m (raw_address (ptr_addr p) 0) (ptr_cap p) 8 Write 1 with
  | Some (RVal _) => Next (pending_store n d m p)
  | Some (RTrap why) => Done (Trap why)
  | Some (RUnchecked why) => Done (Unchecked why)
  | None => Stuck "instruction"
  end.
Proof.
  cbn -[access_res raw_address byte_function byte_env].
  destruct (access_res _ _ _ _ _ _) as [[[]|why|why]|]; reflexivity.
Qed.

Lemma store_granted n d m p :
  raw_address (ptr_addr p) 0 = ptr_addr p ->
  access_res m (ptr_addr p) (ptr_cap p) 8 Write 1 = Some ok ->
  step (byte_env n d) (pending_store n d m p) = Next (after_store n d m p).
Proof.
  intros Zero Grant.
  cbn -[access_res raw_address store_bytes byte_function byte_env Z.modulo].
  now rewrite Zero, Grant.
Qed.

Theorem byte_trap_raw n d m p why m' o :
  access_res m (raw_address (ptr_addr p) 0) (ptr_cap p) 8 Write 1 = Some (RTrap why) ->
  (byte_run n d m p m' o <-> m' = m /\ o = Trap why).
Proof.
  intro Denied. rewrite byte_enter. apply returns_now.
  now rewrite check_decision, Denied.
Qed.

(** An external symbol or an unknown object can leave the
    access check undefined in the general IR model. We keep
    this case distinct from an explicit [[trap]]. *)
Theorem byte_unknown_raw n d m p :
  access_res m (raw_address (ptr_addr p) 0) (ptr_cap p) 8 Write 1 = None ->
  step (byte_env n d) (pending_check n d m p) = Stuck "instruction" /\
  forall m' o, ~ byte_run n d m p m' o.
Proof.
  intro Outside.
  assert (Blocked : step (byte_env n d) (pending_check n d m p) = Stuck "instruction")
    by now rewrite check_decision, Outside.
  split; [exact Blocked|]. intros m' o. rewrite byte_enter.
  intros (t & Run & _ & Final).
  destruct (reachable_cases _ _ _ Run) as [Same|(u & Move & _)]; [congruence|].
  inversion Move; congruence.
Qed.
