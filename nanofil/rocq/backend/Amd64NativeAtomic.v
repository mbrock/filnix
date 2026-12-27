(** Register allocation can move a helper's arguments between
    registers or reload them from the stack. For each atomic
    pointer access we follow the checked address and [[lower]]
    through those moves. We stop at the call instruction, before
    the helper can change either register. *)

From Stdlib Require Import String List.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64LoopOperand
  Amd64LoopGuard Amd64NativeCompilation Amd64LoopPointerAtomic Amd64Atomic
  Amd64AllocatedAtomicStore Amd64PointerCas Amd64AtomicAttempt.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ## The call after allocation

    The store can rely on the origin recorded at function entry.
    A [[cas]] still records the origin at the site and spills its
    replacement pointer before calling the helper. *)

Definition native_setup rc :=
  mkAtomicSetup (atomic_load_setup_lines (rc_cx rc)) (atomic_moves rc) (cas_setup_lines rc).

Lemma native_call_layout rc b index ac :
  call_layout (native_setup rc) ac (rraw_access rc b index ac).
Proof.
  intros setup name addr lower Site.
  destruct Site; cbn [native_setup load_moves store_moves exchange_moves].
  - eexists. split; [reflexivity|apply Amd64LoopPointerAtomic.load_paths].
  - exists []. split.
    + cbn [rraw_access flat_map]. rewrite app_nil_r.
      unfold rpointer_store_effect, atomic_moves. now rewrite <- !app_assoc.
    + apply Amd64LoopPointerAtomic.write_paths, Amd64LoopPointerAtomic.store_arguments.
  - exists (cas_return_lines rc d). split.
    + unfold rraw_access, rraw_cas, cas_setup_lines, cas_moves, cas_operands.
      now rewrite <- !app_assoc.
    + unfold cas_setup_lines, cas_moves. rewrite <- !app_assoc.
      apply Amd64LoopPointerAtomic.write_paths, Amd64LoopPointerAtomic.exchange_arguments.
Qed.

Definition native_tested_atomic rt hs entry code s first side x need rc ac :=
  tested_calls rt hs entry code s first side x need (native_setup rc) ac.

(** The argument facts apply to every arrival at an atomic
    helper, including a call that produces no trace event. *)
Theorem native_atomic_calls rt hs entry code s first side x need rc b index ac :
  placed_at code first (rraw_access rc b index ac) ->
  tested_entry rt hs entry code s first side x need ->
  native_tested_atomic rt hs entry code s first side x need rc ac.
Proof.
  exact (checked_calls _ _ _ _ _ _ _ _ _ _ _ _ (native_call_layout rc b index ac)).
Qed.
