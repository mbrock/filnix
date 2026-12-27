(** We recognize a [[check]] by inspecting the instructions
    immediately before an assembly line. The proof covers
    every visit to that line, even in a loop. A branch can
    target a label, so it cannot enter the middle of this
    sequence of instructions.

    A full guard and a [[check_ahead|check ahead]] use
    the same machine tests. A [[half_check|half check]]
    establishes the comparison and flag tests that its
    own instructions perform. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Layout EmitInst Amd64Word Amd64Machine Amd64Step
  Amd64Checks Amd64Flow Amd64Access Amd64Guarded Amd64Procedure Amd64ProcedureFlow
  Amd64LoopGuard Amd64NativePolicy Amd64LoopAttempt Amd64AuditLines.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The guard before an access

    A proposed guard names the bound or bounds tested,
    the byte count, the required permission and the alignment.
    We check that the size fits the immediate field and that
    the emitter supports the alignment. *)

Record guard_test := GuardTest {
  test_side : option bound;
  test_size : Z;
  test_need : rights;
  test_align : Z
}.

Definition test_lines (cx : ctx) (g : guard_test) :=
  guard_lines cx (test_side g) (test_size g) (test_need g) (test_align g).

Definition supported_test (g : guard_test) :=
  let n := test_size g in
  let al := test_align g in
  ((0 <? n) && (n <? 2 ^ 31) &&
    ((al =? 1) || (al =? 2) || (al =? 4) || (al =? 8)))%Z.

Definition guard_before (code : list line) (pc : nat) (cx : ctx) (g : guard_test) : bool :=
  supported_test g && instructions_before code pc (test_lines cx g).

Lemma supported_test_spec g :
  supported_test g = true <-> supported_check (test_size g) (test_align g).
Proof.
  unfold supported_test, supported_check. rewrite !andb_true_iff, !orb_true_iff.
  rewrite !Z.ltb_lt, !Z.eqb_eq. tauto.
Qed.

Lemma guard_before_spec code pc cx g :
  guard_before code pc cx g = true <->
    supported_check (test_size g) (test_align g) /\
    exists start, pc = start + List.length (test_lines cx g) /\
      placed_at code start (test_lines cx g).
Proof.
  unfold guard_before. now rewrite andb_true_iff, supported_test_spec, instructions_before_spec.
Qed.

Theorem guard_before_sound rt hs entry code s pc cx g n v :
  guard_before code pc cx g = true ->
  arrives rt hs entry code s n pc v ->
  native_policy v (test_side g) (test_size g) (test_need g) (test_align g).
Proof.
  rewrite guard_before_spec. intros (Supported & start & -> & Placed) Seen.
  exact (arrival_native rt hs entry code s start cx _ _ _ _ n v Supported Placed Seen).
Qed.

(** ## The null test before a header load

    The test branches if the [[lower]] word is zero.
    We read its target from the candidate jump and check
    the two complete instructions. The label itself can
    be anywhere in the function. *)

Definition nonzero_lines target :=
  [ins "test" "q" [reg "rcx";reg "rcx"]; ins0 "jz" [sym target]].

Definition preceding_target (code : list line) (pc : nat) :=
  match nth_error code (pc - 1) with
  | Some (Ins _ _ [OSym (ELit (LSym target))]) => Some target
  | _ => None
  end.

Definition nonzero_before (code : list line) (pc : nat) : bool :=
  match preceding_target code pc with
  | Some target => instructions_before code pc (nonzero_lines target)
  | None => false
  end.

Lemma nonzero_before_spec code pc :
  nonzero_before code pc = true <->
  exists start target, pc = start + List.length (nonzero_lines target) /\
    placed_at code start (nonzero_lines target).
Proof.
  unfold nonzero_before. split.
  - destruct (preceding_target code pc) as [target|]; [|discriminate].
    rewrite instructions_before_spec. intros (start & End & Placed).
    exists start,target. exact (conj End Placed).
  - intros (start & target & End & Placed).
    pose proof (Placed 1 (ins0 "jz" [sym target]) eq_refl) as Jump.
    unfold preceding_target. replace (pc - 1) with (start + 1)
      by (cbn [nonzero_lines List.length] in End; lia).
    rewrite Jump. apply instructions_before_spec. exists start. exact (conj End Placed).
Qed.

Lemma nonzero_passed rt hs target u v :
  run_flow rt hs (nonzero_lines target) u = Some (None,v,[]) ->
  get_reg S64 RCX v <> 0%Z.
Proof.
  set (y := get_reg S64 RCX u).
  set (t := set_flags (hs O) (binary_flags BTest S64 y y) u).
  assert (Run : run_flow rt hs (nonzero_lines target) u =
    Some ((if Z.land y y =? 0 then Some target else None)%Z,t,[])) by reflexivity.
  rewrite Run, Z.land_diag. destruct (y =? 0)%Z eqn:Test; [discriminate|].
  intro Step. injection Step as <-. apply Z.eqb_neq in Test. exact Test.
Qed.

Theorem nonzero_before_sound rt hs entry code s pc n v :
  nonzero_before code pc = true ->
  arrives rt hs entry code s n pc v ->
  get_reg S64 RCX v <> 0%Z.
Proof.
  rewrite nonzero_before_spec. intros (start & target & -> & Placed) Seen.
  destruct (arrival_instructions _ _ _ _ _ _ _ _ _ Placed
    ltac:(repeat constructor) ltac:(repeat constructor) Seen)
    as (k & u & _ & _ & Run).
  exact (nonzero_passed _ _ _ _ _ Run).
Qed.

(** ## What the next instruction can assume

    The permission checker needs two local facts about
    the preceding code. A test of the lower word can rule
    out zero. A completed guard can establish the native
    policy for its access. Each execution model must prove
    these implications for its own paths. *)

Definition guard_evidence code pc v :=
  (nonzero_before code pc = true -> get_reg S64 RCX v <> 0%Z) /\
  forall cx g, guard_before code pc cx g = true ->
    native_policy v (test_side g) (test_size g) (test_need g) (test_align g).

Lemma arrival_evidence rt hs entry code s n pc v :
  arrives rt hs entry code s n pc v -> guard_evidence code pc v.
Proof.
  intro Seen. split.
  - intro Test. exact (nonzero_before_sound _ _ _ _ _ _ _ _ Test Seen).
  - intros cx g Test. exact (guard_before_sound _ _ _ _ _ _ _ _ _ _ Test Seen).
Qed.
