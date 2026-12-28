(** The checker learns two different facts along the
    success path of a bounds check. After the null test
    it can read the object header. At the end it can
    justify a whole interval of payload accesses. We
    relate both changes to the lines of the emitted check. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain
  Amd64Checks Amd64Guarded Amd64LoopGuard Amd64AuditGuard Amd64AuditFindGuard
  Amd64AuditOperand.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.

(** ## Recognizing the end of a check

    A null test ends with a jump on zero. Every complete
    guard ends with a different branch. The checker can
    therefore recognize the guard even though it tries
    the null test first. *)

Lemma guard_not_null code pc cx g :
  guard_before code pc cx g = true ->
  nonzero_before code pc = false.
Proof.
  rewrite guard_before_spec. intros (Supported & start & End & Here).
  destruct (nonzero_before code pc) eqn:Test; [|reflexivity].
  apply nonzero_before_spec in Test as (i & target & Size & Other).
  change (pc = i + 2) in Size.
  specialize (Other 1 _ eq_refl).
  pose proof (proj1 (Amd64AuditFindGuard.last_target cx g Supported)) as Positive.
  assert (Same : start + (List.length (test_lines cx g) - 1) = i + 1) by lia.
  destruct (nth_error (test_lines cx g) (List.length (test_lines cx g) - 1))
    as [l|] eqn:Last.
  - specialize (Here _ _ Last). rewrite Same, Other in Here. injection Here as <-.
    destruct g as [[[]|] n [] al]; cbn [test_size test_align] in Supported;
      destruct Supported as (_ & [-> | [-> | [-> | ->]]]); discriminate Last.
  - apply nth_error_None in Last. lia.
Qed.

Lemma null_claim a code pc cx k root :
  nonzero_before code pc = true ->
  supplied a root = true ->
  known_reg (words k) RCX = Some (Origin root 0) ->
  In (Nonzero root) (claims (learn a code pc cx k)).
Proof.
  intros Test Supplied Lower. unfold learn. rewrite Lower, Supplied, Test.
  change (In (Nonzero root) (claims (add_claim k (Nonzero root)))).
  unfold add_claim. destruct (knows _ _) eqn:Known; [now apply knows_spec|now left].
Qed.

(** The input may describe a half check. If the checker
    also recognizes a full check at that position, the
    full check supplies the same interval on its own. *)
Lemma guard_claim a code pc cx k root start g :
  guard_before code pc cx g = true ->
  supplied a root = true ->
  known_reg (words k) RCX = Some (Origin root 0) ->
  known_reg (words k) RAX = Some start ->
  justifies k root start g = true ->
  In (Span root start (test_size g) (test_need g) (test_align g))
    (claims (learn a code pc cx k)).
Proof.
  intros Guard Supplied Lower Address Ready.
  unfold learn. rewrite Lower, Supplied, (guard_not_null _ _ _ _ Guard), Address.
  cbn [Z.eqb andb].
  destruct (find_guard_side _ _ _ _ Guard) as [Found|[_ Found]]; rewrite Found.
  - rewrite Ready. unfold add_claim. destruct (knows _ _) eqn:Known;
      [now apply knows_spec|now left].
  - cbn [justifies test_side test_size test_need test_align].
    unfold add_claim. destruct (knows _ _) eqn:Known; [now apply knows_spec|now left].
Qed.

(** ## Supplying a new fact to a local step

    The local proof can use the new fact as soon as the
    branch falls through. It can keep every old claim
    at the same time. *)

Definition grant k c := Knowledge (words k) (c :: claims k).

Lemma grant_learned a code pc cx k c :
  In c (claims (learn a code pc cx k)) ->
  extends_claims (grant k c) (learn a code pc cx k).
Proof.
  intro Found. destruct (learned_extends a code pc cx k) as [Words Keep].
  split; [exact Words|]. intros x [<-|Old]; [assumption|now apply Keep].
Qed.

Lemma grant_nonzero a code pc cx k root :
  nonzero_before code pc = true ->
  supplied a root = true ->
  known_reg (words k) RCX = Some (Origin root 0) ->
  extends_claims (grant k (Nonzero root)) (learn a code pc cx k).
Proof. intros. now apply grant_learned, null_claim. Qed.

Lemma grant_full a code pc cx k root start n r al :
  guard_before code pc cx (GuardTest None n r al) = true ->
  supplied a root = true ->
  known_reg (words k) RCX = Some (Origin root 0) ->
  known_reg (words k) RAX = Some start ->
  extends_claims (grant k (Span root start n r al)) (learn a code pc cx k).
Proof.
  intros Guard Supplied Lower Address. apply grant_learned.
  exact (guard_claim _ _ _ _ _ _ _ _ Guard Supplied Lower Address eq_refl).
Qed.

Lemma placed_instructions code pc lines :
  placed code pc lines -> placed_at code pc lines.
Proof.
  revert pc. induction lines as [|l lines IH]; intros pc Seen [|i] x Here; try discriminate.
  - injection Here as <-. rewrite Nat.add_0_r. exact (proj1 Seen).
  - rewrite Nat.add_succ_r, <- Nat.add_succ_l. exact (IH _ (proj2 Seen) i x Here).
Qed.
